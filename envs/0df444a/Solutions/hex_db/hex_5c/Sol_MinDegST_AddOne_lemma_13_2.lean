-- Prove2me | solution 1 for MinDegST.AddOne.lemma_13_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T18:34:10.558159+00:00
-- url     : https://prove2.me/submissions/b5e64b09-f00a-40b4-be82-e6bbdf0abd84

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine
import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_c6.hex_c7.Def_MinDegST_AddOne_Inputs
import Theorems.hex_77.hex_5a.Thm_MinDegST_F13_exists_merge_program

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false

namespace MinDegST.RAM
open CongruencyTU MinDegST.AddOne Function

/-! ## The compiler -/

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .seq s t => s.size + t.size
  | .ifle _ _ s t => s.size + t.size + 2
  | .whilelt _ _ body => body.size + 2
  | _ => 1

/-- Code for a statement placed at absolute address `base`; `jle 0 0` is the unconditional jump. -/
def Stmt.comp : ℕ → Stmt → Program
  | _, .skip => []
  | _, .const d c => [.const d c]
  | _, .copy d s => [.copy d s]
  | _, .add d a b => [.add d a b]
  | _, .sub d a b => [.sub d a b]
  | _, .mul d a b => [.mul d a b]
  | _, .div d a b => [.div d a b]
  | _, .mod d a b => [.mod d a b]
  | _, .load d a => [.load d a]
  | _, .store a s => [.store a s]
  | base, .seq s t => s.comp base ++ t.comp (base + s.size)
  | base, .ifle x y s t =>
      [.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2)
  | base, .whilelt x y body =>
      [.jle y x (base + body.size + 2)] ++ body.comp (base + 1) ++ [.jle 0 0 base]

/-- The whole program: the statement, then `halt`. -/
def program (s : Stmt) : Program := s.comp 0 ++ [.halt]

/-! ## Compiler correctness -/

/-- The machine state of a deterministic run. -/
def mk (pc : ℕ) (σ : Regs) (cost : ℕ) : State := ⟨pc, σ, 0, cost, 0, 0⟩

abbrev stepD (P : Program) : State → State := step P noOracle noCoins

/-- From registers `σ` at `pc`, `k` steps reach `σ'` at `pc'`; all registers on the way are
bounded by `V` provided the initial ones are. -/
def Reach (P : Program) (V : ℕ) (pc : ℕ) (σ : Regs) (k : ℕ) (pc' : ℕ) (σ' : Regs) : Prop :=
  Bounded V σ → Bounded V σ' ∧ ∀ c, (stepD P)^[k] (mk pc σ c) = mk pc' σ' (c + k) ∧
    ∀ t ≤ k, Bounded V ((stepD P)^[t] (mk pc σ c)).reg

theorem Reach.refl (P : Program) (V pc : ℕ) (σ : Regs) : Reach P V pc σ 0 pc σ := by
  intro hb
  refine ⟨hb, fun c => ⟨rfl, fun t ht => ?_⟩⟩
  obtain rfl : t = 0 := by omega
  exact hb

theorem Reach.trans {P : Program} {V pc₀ pc₁ pc₂ k₁ k₂ : ℕ} {σ₀ σ₁ σ₂ : Regs}
    (h₁ : Reach P V pc₀ σ₀ k₁ pc₁ σ₁) (h₂ : Reach P V pc₁ σ₁ k₂ pc₂ σ₂) :
    Reach P V pc₀ σ₀ (k₁ + k₂) pc₂ σ₂ := by
  intro hb
  obtain ⟨hb1, h1⟩ := h₁ hb
  obtain ⟨hb2, h2⟩ := h₂ hb1
  refine ⟨hb2, fun c => ?_⟩
  obtain ⟨e1, d1⟩ := h1 c
  obtain ⟨e2, d2⟩ := h2 (c + k₁)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [add_comm k₁ k₂, Function.iterate_add_apply, e1, e2, add_assoc, add_comm k₂ k₁]
  · by_cases h : t ≤ k₁
    · exact d1 t h
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + k₁ := ⟨t - k₁, by omega⟩
      rw [Function.iterate_add_apply, e1]
      exact d2 u (by omega)

theorem Reach.one {P : Program} {V pc pc' : ℕ} {σ σ' : Regs}
    (h : ∀ c, stepD P (mk pc σ c) = mk pc' σ' (c + 1))
    (hb' : Bounded V σ → Bounded V σ') : Reach P V pc σ 1 pc' σ' := by
  intro hb
  refine ⟨hb' hb, fun c => ⟨by simpa using h c, fun t ht => ?_⟩⟩
  rcases t with _ | t
  · exact hb
  · obtain rfl : t = 0 := by omega
    simp only [zero_add, Function.iterate_one, h c]
    exact hb' hb

theorem comp_length (s : Stmt) : ∀ base, (s.comp base).length = s.size := by
  induction s with
  | seq s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]
  | ifle x y s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]; omega
  | whilelt x y body ih => intro base; simp [Stmt.comp, Stmt.size, ih]
  | _ => intro base; simp [Stmt.comp, Stmt.size]

theorem get_head {P pre post l : Program} {base : ℕ} {ins : Instr}
    (hP : P = pre ++ (ins :: l) ++ post) (hpre : pre.length = base) : P[base]? = some ins := by
  subst hP hpre
  rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp

/-- One data instruction. -/
theorem reach_ins {P pre post : Program} {base d : ℕ} {ins : Instr} {V : ℕ} {σ : Regs} {v : ℤ}
    (hP : P = pre ++ [ins] ++ post) (hpre : pre.length = base)
    (hstep : ∀ c, P[base]? = some ins →
      stepD P (mk base σ c) = (mk base σ c).setNext d v)
    (hv : Bounded V σ → v.natAbs ≤ V) :
    Reach P V base σ 1 (base + 1) (Function.update σ d v) := by
  refine Reach.one (fun c => ?_) (fun hb => bounded_update hb d (hv hb))
  rw [hstep c (get_head hP hpre)]
  rfl

/-- One conditional jump. -/
theorem reach_jle {P : Program} {V base a b target : ℕ} {σ : Regs}
    (h : P[base]? = some (.jle a b target)) :
    Reach P V base σ 1 (if σ a ≤ σ b then target else base + 1) σ := by
  refine Reach.one (fun c => ?_) id
  simp [stepD, step, mk, h]
  congr

theorem sim {V : ℕ} {P : Program} {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    ∀ (base : ℕ) (pre post : Program), P = pre ++ s.comp base ++ post →
      pre.length = base → Reach P V base σ k (base + s.size) σ' := by
  induction h with
  | skip σ => intro base pre post _ _; exact Reach.refl _ _ _ _
  | const d c σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | copy d s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | add d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | sub d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mul d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | div d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mod d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | load d a σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb _)
  | store a s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ihs iht =>
    intro base pre post hP hpre
    have h1 := ihs base pre (t.comp (base + s.size) ++ post)
      (by rw [hP]; simp [Stmt.comp]) hpre
    have h2 := iht (base + s.size) (pre ++ s.comp base) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length])
    simpa [Stmt.size, add_assoc] using h1.trans h2
  | ifle_t x y s t σ σ' k hle _ ihs =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + t.size + 2) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_pos hle] at this
    have h1 := ihs (base + t.size + 2)
      (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)]) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length]; omega)
    have := h0.trans h1
    rw [show 1 + k = k + 1 by omega] at this
    rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
      simp [Stmt.size]; omega]
  | ifle_f x y s t σ σ' k hle _ iht =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg hle] at this
    have h1 := iht (base + 1) (pre ++ [Instr.jle x y (base + t.size + 2)])
      ([Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2) ++ post)
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)) ++
        (Instr.jle 0 0 (base + t.size + 2 + s.size) :: s.comp (base + t.size + 2)) ++
        post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)).length =
        base + 1 + t.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + t.size) σ' 1 (base + (Stmt.ifle x y s t).size) σ' := by
      have := reach_jle (V := V) (σ := σ') (get_head hP2 hl2)
      rw [if_pos (le_refl (σ' 0))] at this
      rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
        simp [Stmt.size]; omega]
    have := (h0.trans h1).trans h2
    rwa [show 1 + k + 1 = k + 2 by omega] at this
  | while_done x y body σ hlt =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
    rw [if_pos (not_lt.mp hlt)] at this
    rwa [show base + (Stmt.whilelt x y body).size = base + body.size + 2 by
      simp [Stmt.size]; omega]
  | while_step x y body σ σ₁ σ₂ k₁ k₂ hlt _ _ ihb ihr =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg (not_le.mpr hlt)] at this
    have h1 := ihb (base + 1) (pre ++ [Instr.jle y x (base + body.size + 2)])
      ([Instr.jle 0 0 base] ++ post) (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)) ++
        [Instr.jle 0 0 base] ++ post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)).length =
        base + 1 + body.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + body.size) σ₁ 1 base σ₁ := by
      have := reach_jle (V := V) (σ := σ₁) (get_head hP2 hl2)
      rwa [if_pos (le_refl (σ₁ 0))] at this
    have h3 := ihr base pre post hP hpre
    have := ((h0.trans h1).trans h2).trans h3
    rwa [show 1 + k₁ + 1 + k₂ = k₁ + k₂ + 2 by omega] at this

/-- Neither coins nor queries occur in compiled code. -/
theorem comp_det (s : Stmt) : ∀ base, ∀ i ∈ s.comp base,
    (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
  induction s with
  | skip => intro base i hi; simp [Stmt.comp] at hi
  | seq s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ihs _ i hi
    · exact iht _ i hi
  | ifle x y s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · subst hi; simp
    · exact iht _ i hi
    · subst hi; simp
    · exact ihs _ i hi
  | whilelt x y body ih =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | hi
    · subst hi; simp
    · exact ih _ i hi
    · subst hi; simp
  | _ =>
    intro base i hi
    simp [Stmt.comp] at hi
    subst hi
    simp

theorem program_det (s : Stmt) :
    (∀ d, Instr.coin d ∉ program s) ∧ ∀ a, Instr.query a ∉ program s := by
  have key : ∀ i ∈ program s, (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
    intro i hi
    simp only [program, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact comp_det s 0 i hi
    · subst hi; simp
  exact ⟨fun d h => (key _ h).1 d rfl, fun a h => (key _ h).2 a rfl⟩

theorem run_eq_iterate (P : Program) (I : List ℤ) (t : ℕ) :
    run P noOracle noCoins I t = (stepD P)^[t] (initState I) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- **Compiler correctness.** A terminating execution of cost `k` from the input registers is a
machine run that is halted after `k` steps with cost `k` and the same registers, and every register
at every step of the (infinite) run is bounded by `V`. -/
theorem program_correct {V k : ℕ} {s : Stmt} {I : List ℤ} {σ' : Regs}
    (hb : Bounded V (initState I).reg) (h : Exec V s (initState I).reg k σ') :
    isHalted (program s) (run (program s) noOracle noCoins I k) = true ∧
      (run (program s) noOracle noCoins I k).cost = k ∧
      (run (program s) noOracle noCoins I k).reg = σ' ∧
      ∀ t j, ((run (program s) noOracle noCoins I t).reg j).natAbs ≤ V := by
  have hR := sim (P := program s) h 0 [] [.halt] (by simp [program]) rfl
  obtain ⟨_, h1⟩ := hR hb
  obtain ⟨he, hd⟩ := h1 0
  have hinit : initState I = mk 0 (initState I).reg 0 := rfl
  have hk : run (program s) noOracle noCoins I k = mk s.size σ' k := by
    rw [run_eq_iterate, hinit, he]; simp
  have hhalt : (program s)[s.size]? = some .halt := by
    rw [program, List.getElem?_append_right (by rw [comp_length])]
    simp [comp_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk]; simp [isHalted, mk, hhalt]
  · rw [hk]; rfl
  · rw [hk]; rfl
  · intro t j
    by_cases ht : t ≤ k
    · rw [run_eq_iterate, hinit]; exact hd t ht j
    · have hfix : ∀ u, (stepD (program s))^[u] (mk s.size σ' k) = mk s.size σ' k := by
        intro u
        refine Function.iterate_fixed ?_ u
        simp [stepD, step, mk, hhalt]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + k := ⟨t - k, by omega⟩
      rw [run_eq_iterate, Function.iterate_add_apply, ← run_eq_iterate _ _ k, hk, hfix]
      have := hd k le_rfl
      rw [he] at this
      exact this j

def outputRegs (σ : Regs) : List ℤ := readBlock σ 0 (σ 0).toNat

theorem outputRegs_eq {σ : Regs} {l : List ℤ} (h0 : σ 0 = l.length)
    (h : ∀ i (hi : i < l.length), σ (i + 1) = l[i]) : outputRegs σ = l := by
  unfold outputRegs readBlock
  rw [h0, Int.toNat_natCast]
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, zero_add]
  rw [add_comm]
  exact h i h2

/-- The initial registers of an input of natural numbers below `M` are bounded. -/
theorem bounded_init {V : ℕ} (I : List ℤ) (hL : I.length ≤ V) (h : ∀ z ∈ I, z.natAbs ≤ V) :
    Bounded V (initState I).reg := by
  intro j
  simp only [initState]
  split_ifs
  · simpa using hL
  · rw [List.getD_eq_getElem?_getD]
    cases hj : I[j - 1]? with
    | none => simp
    | some z => exact h z (List.mem_of_getElem? hj)

/-- A value bounded by `C · (scale + 2)` fits in a word of width `Nat.size C + 1`. -/
theorem size_le_word {v C scale : ℕ} (h : v ≤ C * (scale + 2)) :
    Nat.size v ≤ (Nat.size C + 1) * (1 + Nat.log2 (2 + scale)) := by
  have h1 : scale + 2 < 2 ^ (Nat.log2 (2 + scale) + 1) := by
    rw [add_comm scale 2, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : C < 2 ^ Nat.size C := Nat.lt_size_self C
  have h3 : v < 2 ^ (Nat.size C + (Nat.log2 (2 + scale) + 1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul'' h2 h1)
  refine le_trans (Nat.size_le.mpr h3) ?_
  have : (Nat.size C + 1) * (1 + Nat.log2 (2 + scale)) =
      Nat.size C + (Nat.log2 (2 + scale) + 1) + Nat.size C * Nat.log2 (2 + scale) := by ring
  omega

/-- **Packaging.** From a `Runs` statement about `s` on the input registers to the mission's
`WordBounded` and `HaltsWithin` for the compiled program. -/
theorem haltsWithin_of_runs {V : ℕ} {s : Stmt} {I : List ℤ} {C scale : ℕ} {Bd : ℝ}
    {Good : List ℤ → Prop} (hb : Bounded V (initState I).reg) (hV : V ≤ C * (scale + 2))
    (h : Runs V s (initState I).reg (fun k σ' => (k : ℝ) ≤ Bd ∧ Good (outputRegs σ'))) :
    WordBounded (program s) I (Nat.size C + 1) scale ∧ HaltsWithin (program s) I Bd Good := by
  obtain ⟨k, σ', hex, hk, hg⟩ := h
  obtain ⟨hh, hc, hr, hbd⟩ := program_correct hb hex
  refine ⟨fun t j => size_le_word (le_trans (hbd t j) hV), k, hh, ?_, ?_⟩
  · rw [hc]; exact hk
  · have : outputOf (run (program s) noOracle noCoins I k) = outputRegs σ' := by
      unfold outputOf outputRegs; rw [hr]
    rw [this]; exact hg

theorem deterministic_program (s : Stmt) : Deterministic (program s) := program_det s

end MinDegST.RAM
end

section
/-! Helpers for the final solution (copies of the helpers of Lemma 14.6). -/

set_option autoImplicit false

open Classical

namespace MinDegST.Red

open MinDegST.AddOne MinDegST.RAM MinDegST.Reg SimpleGraph CongruencyTU Function

variable {n : ℕ}

theorem eadj_snoc' (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : eadj (es ++ [e]) = addEdge (eadj es) e := by
  simp [eadj]

theorem mem_eadj' (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ eadj es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    have step : ∀ (g : ℕ → List ℕ) (x y v w : ℕ), w ∈ add1 g x y v ↔ (v = x ∧ w = y) ∨ w ∈ g v := by
      intro g x y v w
      unfold add1
      by_cases h : v = x
      · subst h; simp
      · simp [h]
    obtain ⟨a, b⟩ := e
    rw [eadj_snoc']
    unfold addEdge
    rw [step, step, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

def valPairs (l : List (Fin n × Fin n)) : List (ℕ × ℕ) := l.map fun p => (p.1.val, p.2.val)

lemma valPairs_length (l : List (Fin n × Fin n)) : (valPairs l).length = l.length :=
  List.length_map _

lemma valPairs_lt (l : List (Fin n × Fin n)) : ∀ e ∈ valPairs l, e.1 < n ∧ e.2 < n := by
  intro e he
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
  exact ⟨p.1.isLt, p.2.isLt⟩

lemma pairs_cast (l : List (Fin n × Fin n)) :
    (pairs (valPairs l)).map (fun a : ℕ => (a : ℤ)) = encPairs l := by
  unfold pairs valPairs encPairs
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr (fun p _ => rfl)

lemma eadj_mem {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (a : Fin n) (w : ℕ) : w ∈ eadj (valPairs l) a.val ↔ ∃ b : Fin n, b.val = w ∧ H.Adj a b := by
  rw [mem_eadj']
  have key : ∀ x y : ℕ, (x, y) ∈ valPairs l ↔ ∃ p ∈ l, p.1.val = x ∧ p.2.val = y := by
    intro x y
    simp [valPairs]
  rw [key, key]
  constructor
  · rintro (⟨p, hp, e1, e2⟩ | ⟨p, hp, e1, e2⟩)
    · have := h.1 p hp
      have e : p.1 = a := Fin.val_injective e1
      exact ⟨p.2, e2, e ▸ this⟩
    · have := (h.1 p hp).symm
      have e : p.2 = a := Fin.val_injective e2
      exact ⟨p.1, e1, e ▸ this⟩
  · rintro ⟨b, rfl, hab⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.1 (h.2.2 s(a, b) hab)
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨p, hp, by rw [e1], by rw [e2]⟩
    · exact Or.inr ⟨p, hp, by rw [e1], by rw [e2]⟩

lemma eadj_nodup (es : List (ℕ × ℕ)) (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hnd : (es.map fun e => s(e.1, e.2)).Nodup) (v : ℕ) : (eadj es v).Nodup := by
  induction es using List.reverseRecOn generalizing v with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    obtain ⟨a, b⟩ := e
    rw [List.map_append, List.nodup_append] at hnd
    have hab : a ≠ b := hne (a, b) (by simp)
    have ih' := ih (fun e he => hne e (List.mem_append_left _ he)) hnd.1
    have fresh : (a, b) ∉ es ∧ (b, a) ∉ es := by
      constructor
      · intro h
        exact hnd.2.2 s(a, b) (List.mem_map.2 ⟨_, h, rfl⟩) s(a, b) (by simp) rfl
      · intro h
        exact hnd.2.2 s(a, b) (List.mem_map.2 ⟨_, h, Sym2.eq_swap⟩) s(a, b) (by simp) rfl
    have na : b ∉ eadj es a := fun h => by
      rcases (mem_eadj' es a b).1 h with h | h
      exacts [fresh.1 h, fresh.2 h]
    have nb : a ∉ eadj es b := fun h => by
      rcases (mem_eadj' es b a).1 h with h | h
      exacts [fresh.2 h, fresh.1 h]
    rw [eadj_snoc']
    unfold addEdge add1
    simp only
    by_cases h1 : v = b
    · subst h1
      rw [Function.update_self, Function.update_of_ne hab.symm]
      exact List.nodup_cons.2 ⟨nb, ih' _⟩
    · rw [Function.update_of_ne h1]
      by_cases h2 : v = a
      · subst h2
        rw [Function.update_self]
        exact List.nodup_cons.2 ⟨na, ih' _⟩
      · rw [Function.update_of_ne h2]
        exact ih' _

lemma eadj_nodup_of {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (v : ℕ) : (eadj (valPairs l) v).Nodup := by
  refine eadj_nodup _ (fun e he => ?_) ?_ v
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    exact fun e => (h.1 p hp).ne (Fin.val_injective e)
  · have : (valPairs l).map (fun e => s(e.1, e.2))
        = (l.map fun p => s(p.1, p.2)).map (Sym2.map Fin.val) := by
      simp [valPairs, Function.comp_def]
    rw [this]
    exact h.2.1.map (Sym2.map.injective Fin.val_injective)

/-! ## Logarithms and words -/

lemma one_le_logb (n : ℕ) : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (0 : ℝ) ≤ n := by positivity
  linarith

lemma size_le_logb (n : ℕ) : (Nat.size n : ℝ) + 2 ≤ 4 * Real.logb 2 ((n : ℝ) + 2) := by
  have h1 := one_le_logb n
  have h2 : (Nat.size n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) + 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · have hs : 0 < Nat.size n := Nat.size_pos.2 h
      have hp : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
      have : ((Nat.size n - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
        have : ((2 ^ (Nat.size n - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp
        push_cast at this
        linarith
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
  linarith

lemma getD_zero {I : List ℤ} {a : ℕ} (h : I.length < a) : I.getD (a - 1) 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

/-- The initial registers of a natural input. -/
lemma init_facts (I : List ℕ) (σ : RAM.Regs)
    (hσ : σ = (initState (I.map fun a : ℕ => (a : ℤ))).reg) :
    σ 0 = (I.length : ℤ) ∧ Seg σ 1 I ∧ ∀ a, I.length < a → σ a = 0 := by
  subst hσ
  refine ⟨by simp [initState], fun i hi => ?_, fun a ha => ?_⟩
  · have : 1 + i ≠ 0 := by omega
    simp only [initState, if_neg this, show 1 + i - 1 = i by omega]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  · have : a ≠ 0 := by omega
    simp only [initState, if_neg this]
    exact getD_zero (by rw [List.length_map]; exact ha)

lemma out_facts {σ : RAM.Regs} {l : List ℕ} (h0 : σ 0 = (l.length : ℤ)) (h : Seg σ 1 l) :
    RAM.outputRegs σ = l.map fun a : ℕ => (a : ℤ) := by
  refine RAM.outputRegs_eq (by rw [h0, List.length_map]) (fun i hi => ?_)
  rw [List.length_map] at hi
  rw [List.getElem_map, Nat.add_comm i 1]
  exact h i hi

lemma eadj_length {H : SimpleGraph (Fin n)} {l : List (Fin n × Fin n)} (h : IsEdgeListOf H l)
    (a : Fin n) : (eadj (valPairs l) a.val).length = deg H a := by
  rw [← List.toFinset_card_of_nodup (eadj_nodup_of h a.val)]
  have : (eadj (valPairs l) a.val).toFinset
      = (Finset.univ.filter fun w => H.Adj a w).image Fin.val := by
    ext w
    rw [List.mem_toFinset, eadj_mem h, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, e, hb⟩ => ⟨b, hb, e⟩, fun ⟨b, hb, e⟩ => ⟨b, e, hb⟩⟩
  rw [this, Finset.card_image_of_injective _ Fin.val_injective]
  rfl

lemma forest_edges_le {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) (hn : 0 < n)
    {fs : List (Fin n × Fin n)} (hfs : IsEdgeListOf F fs) : fs.length ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, hle, _, hT⟩ := (connected_top (V := Fin n)).exists_isTree_le_of_le_of_isAcyclic
    (le_top (a := F)) hF
  have hc := hT.card_edgeFinset
  have : (fs.map fun p => s(p.1, p.2)).toFinset ⊆ T.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    rw [mem_edgeFinset]
    exact hle (hfs.1 p hp)
  have := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup hfs.2.1, List.length_map] at this
  rw [Fintype.card_fin] at hc
  omega

lemma vertices_le_edges {G : SimpleGraph (Fin n)} (hG : G.Connected)
    {es : List (Fin n × Fin n)} (hes : IsEdgeListOf G es) : n ≤ es.length + 1 := by
  have h := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have : G.edgeSet ⊆ ((es.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n))) := by
    intro e he
    simpa using hes.2.2 e he
  have h2 := Nat.card_mono (Finset.finite_toSet _) this
  rw [Nat.card_eq_card_toFinset (((es.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n)))),
    Finset.toFinset_coe] at h2
  have h3 := List.toFinset_card_le (es.map fun p => s(p.1, p.2))
  rw [List.length_map] at h3
  omega

end MinDegST.Red
end

section
/-! The abstract model of the region procedure on a rooted tree: connected node sets, the merge
step, and the union-find state with union by size. -/

set_option autoImplicit false

namespace MinDegST.Reg

open Function

/-! ## Rooted trees -/

/-! ## The merge step -/

/-! ## The family of classes -/

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

end uf

/-! ## Ancestors, and the parent of the deeper top -/

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

end anc

/-! ## One merge step from the invariant of the merge loop -/

end MinDegST.Reg
end

section
/-! Relating the abstract model on natural numbers to the region procedure of the mission. -/

set_option autoImplicit false

open Classical

namespace MinDegST.Reg

open MinDegST.AddOne SimpleGraph

variable {n : ℕ}

/-! ## Connected sets of a forest -/

def FConn (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : F.Walk u v, ∀ a ∈ p.support, a ∈ S

lemma mem_pathVerts {F : SimpleGraph (Fin n)} {x y v : Fin n} :
    v ∈ pathVerts F x y ↔ ∃ p : F.Walk x y, p.IsPath ∧ v ∈ p.support := by
  simp [pathVerts]

lemma path_sub_walk {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) : ∀ a ∈ p.support, a ∈ q.support := by
  intro a ha
  have h : (⟨p, hp⟩ : F.Path u v) = q.toPath := hF.path_unique _ _
  have h' : p = (q.toPath : F.Walk u v) := congrArg Subtype.val h
  rw [h'] at ha
  exact SimpleGraph.Walk.support_toPath_subset q ha

lemma walk_eq {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) (hq : q.IsPath) : p = q :=
  congrArg Subtype.val (hF.path_unique ⟨p, hp⟩ ⟨q, hq⟩)

lemma pathVerts_sub_conn {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {S : Finset (Fin n)}
    (hS : FConn F S) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) : pathVerts F u v ⊆ S := by
  intro a ha
  obtain ⟨p, hp, hap⟩ := mem_pathVerts.1 ha
  obtain ⟨q, hq⟩ := hS u hu v hv
  exact hq a (path_sub_walk hF hp a hap)

lemma conn_of_center {F : SimpleGraph (Fin n)} {S : Finset (Fin n)} (c : Fin n)
    (h : ∀ u ∈ S, ∃ p : F.Walk u c, ∀ a ∈ p.support, a ∈ S) : FConn F S := by
  intro u hu v hv
  obtain ⟨p, hp⟩ := h u hu
  obtain ⟨q, hq⟩ := h v hv
  refine ⟨p.append q.reverse, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  exact ha.elim (hp a) (hq a)

lemma conn_reach (F H : SimpleGraph (Fin n)) (hHF : H ≤ F) (x : Fin n) (S : Finset (Fin n))
    (hS : ∀ v, v ∈ S ↔ H.Reachable x v) : FConn F S := by
  refine conn_of_center x (fun u hu => ?_)
  obtain ⟨p⟩ := ((hS u).1 hu).symm
  refine ⟨p.mapLe hHF, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at ha
  exact (hS a).2 (((hS u).1 hu).trans ⟨p.takeUntil a ha⟩)

lemma conn_pathVerts {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) (x y : Fin n) :
    FConn F (pathVerts F x y) := by
  intro u hu v hv
  obtain ⟨p, hp, hup⟩ := mem_pathVerts.1 hu
  have hvp : v ∈ p.support := by
    obtain ⟨p', hp', hvp'⟩ := mem_pathVerts.1 hv
    exact path_sub_walk hF hp' v hvp'
  refine ⟨(p.takeUntil u hup).reverse.append (p.takeUntil v hvp), fun a ha => ?_⟩
  refine mem_pathVerts.2 ⟨p, hp, ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  rcases ha with ha | ha
  · exact p.support_takeUntil_subset hup ha
  · exact p.support_takeUntil_subset hvp ha

/-! ## Names -/

def valSet (T : Finset (Fin n)) : Finset ℕ := T.image Fin.val

def lift (n : ℕ) (R : Finset ℕ) : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ R

lemma mem_lift {R : Finset ℕ} {v : Fin n} : v ∈ lift n R ↔ v.val ∈ R := by simp [lift]

lemma mem_valSet {T : Finset (Fin n)} {a : ℕ} : a ∈ valSet T ↔ ∃ v ∈ T, v.val = a := by
  simp [valSet]

lemma val_mem_valSet {T : Finset (Fin n)} {v : Fin n} : v.val ∈ valSet T ↔ v ∈ T := by
  rw [mem_valSet]
  exact ⟨fun ⟨w, hw, e⟩ => Fin.val_injective e ▸ hw, fun h => ⟨v, h, rfl⟩⟩

lemma lt_of_mem_valSet {T : Finset (Fin n)} {a : ℕ} (h : a ∈ valSet T) : a < n := by
  obtain ⟨v, _, rfl⟩ := mem_valSet.1 h
  exact v.isLt

lemma lift_inj {R S : Finset ℕ} (hR : ∀ a ∈ R, a < n) (hS : ∀ a ∈ S, a < n)
    (h : lift n R = lift n S) : R = S := by
  ext a
  constructor
  · intro ha
    have : (⟨a, hR a ha⟩ : Fin n) ∈ lift n R := mem_lift.2 ha
    rw [h] at this
    exact mem_lift.1 this
  · intro ha
    have : (⟨a, hS a ha⟩ : Fin n) ∈ lift n S := mem_lift.2 ha
    rw [← h] at this
    exact mem_lift.1 this

/-! ## Distances from a root in a forest -/

variable {F : SimpleGraph (Fin n)} {r : Fin n}

lemma length_eq_dist (hF : F.IsAcyclic) {v : Fin n} {p : F.Walk r v} (hp : p.IsPath) :
    p.length = F.dist r v := by
  obtain ⟨q, hq, hl⟩ := (show F.Reachable r v from ⟨p⟩).exists_path_of_dist
  rw [walk_eq hF hp hq, hl]

lemma exists_path {v : Fin n} (h : F.Reachable r v) : ∃ p : F.Walk r v, p.IsPath := by
  obtain ⟨p, hp, _⟩ := h.exists_path_of_dist
  exact ⟨p, hp⟩

/-- Along an edge, either one end extends the path to the other. -/
lemma adj_path (hF : F.IsAcyclic) {a b : Fin n} (h : F.Adj a b) {p : F.Walk r b}
    (hp : p.IsPath) (ha : a ∈ p.support) :
    ∃ q : F.Walk r a, q.IsPath ∧ p = q.concat h := by
  refine ⟨p.takeUntil a ha, hp.takeUntil ha, ?_⟩
  have h1 : (p.dropUntil a ha).IsPath := hp.dropUntil ha
  have h2 : (Walk.cons h Walk.nil : F.Walk a b).IsPath := by
    rw [Walk.cons_isPath_iff]
    exact ⟨Walk.IsPath.nil, by simpa using h.ne⟩
  have e := walk_eq hF h1 h2
  conv_lhs => rw [← p.take_spec ha, e]
  rw [Walk.concat_eq_append]

lemma adj_dist (hF : F.IsAcyclic) {a b : Fin n} (h : F.Adj a b) (ha : F.Reachable r a) :
    F.dist r b = F.dist r a + 1 ∨ F.dist r a = F.dist r b + 1 := by
  have hb : F.Reachable r b := ha.trans h.reachable
  obtain ⟨p, hp⟩ := exists_path hb
  by_cases hm : a ∈ p.support
  · obtain ⟨q, hq, e⟩ := adj_path hF h hp hm
    left
    rw [← length_eq_dist hF hp, ← length_eq_dist hF hq, e, Walk.length_concat]
  · right
    have hq : (p.concat h.symm).IsPath := hp.concat hm h.symm
    rw [← length_eq_dist hF hp, ← length_eq_dist hF hq, Walk.length_concat]

lemma par_unique (hF : F.IsAcyclic) {a a' b : Fin n} (h : F.Adj a b) (h' : F.Adj a' b)
    (hr : F.Reachable r a) (hr' : F.Reachable r a') (d : F.dist r a + 1 = F.dist r b)
    (d' : F.dist r a' + 1 = F.dist r b) : a = a' := by
  have hb : F.Reachable r b := hr.trans h.reachable
  obtain ⟨p, hp⟩ := exists_path hb
  have key : ∀ c : Fin n, F.Adj c b → F.Reachable r c → F.dist r c + 1 = F.dist r b →
      c = p.penultimate := by
    intro c hc hrc hd
    by_cases hm : c ∈ p.support
    · obtain ⟨q, _, e⟩ := adj_path hF hc hp hm
      rw [e, Walk.penultimate_concat]
    · have hq : (p.concat hc.symm).IsPath := hp.concat hm hc.symm
      have := length_eq_dist hF hq
      rw [Walk.length_concat, length_eq_dist hF hp] at this
      omega
  rw [key a h hr d, key a' h' hr' d']

/-- Once a path steps away from the root it keeps going away. -/
lemma down_path (hF : F.IsAcyclic) {t : Fin n} : ∀ {v : Fin n} (p : F.Walk v t), p.IsPath →
    F.Reachable r v → ∀ {u : Fin n} (h : F.Adj v u) (q : F.Walk u t), p = .cons h q →
    F.dist r u = F.dist r v + 1 → F.dist r v < F.dist r t := by
  intro v p
  induction p with
  | nil => intro _ _ u h q e; cases e
  | @cons v w t h q ih =>
    intro hp hv u h' q' e hd
    cases e
    rw [Walk.cons_isPath_iff] at hp
    have hw : F.Reachable r w := hv.trans h.reachable
    cases hq : q with
    | nil => omega
    | @cons _ x _ h2 q2 =>
      have hxv : x ≠ v := by
        intro e
        apply hp.2
        rw [hq, ← e, Walk.support_cons]
        exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      have hx : F.dist r x = F.dist r w + 1 := by
        rcases adj_dist hF h2 hw with c | c
        · exact c
        · exact absurd (par_unique hF h2.symm h (hw.trans h2.reachable) hv c.symm hd.symm) hxv
      have := ih hp.1 hw h2 q2 hq hx
      omega

/-! ## The rooted tree of a connected set -/

/-- The parent of `v` towards the root `r`. -/
noncomputable def par (F : SimpleGraph (Fin n)) (r v : Fin n) : Fin n :=
  if h : ∃ w, F.Adj w v ∧ F.Reachable r w ∧ F.dist r w + 1 = F.dist r v then Classical.choose h
  else v

/-- The parent code: the root gets the code `c`. -/
noncomputable def prF (F : SimpleGraph (Fin n)) (r : Fin n) (c : ℕ) (a : ℕ) : ℕ :=
  if h : a < n then (if (⟨a, h⟩ : Fin n) = r then c else (par F r ⟨a, h⟩).val + 1) else 0

noncomputable def depF (F : SimpleGraph (Fin n)) (r : Fin n) (a : ℕ) : ℕ :=
  if h : a < n then F.dist r ⟨a, h⟩ else 0

noncomputable def pathF (F : SimpleGraph (Fin n)) (x y : ℕ) : Finset ℕ :=
  if h : x < n ∧ y < n then valSet (pathVerts F ⟨x, h.1⟩ ⟨y, h.2⟩) else ∅

lemma prF_val (c : ℕ) (v : Fin n) : prF F r c v.val = if v = r then c else (par F r v).val + 1 := by
  simp [prF, v.isLt]

lemma depF_val (v : Fin n) : depF F r v.val = F.dist r v := by simp [depF, v.isLt]

lemma pathF_val (x y : Fin n) : pathF F x.val y.val = valSet (pathVerts F x y) := by
  simp [pathF, x.isLt, y.isLt]

lemma par_eq (hF : F.IsAcyclic) {v w : Fin n} (h : F.Adj w v) (hw : F.Reachable r w)
    (d : F.dist r w + 1 = F.dist r v) : par F r v = w := by
  have he : ∃ w, F.Adj w v ∧ F.Reachable r w ∧ F.dist r w + 1 = F.dist r v := ⟨w, h, hw, d⟩
  unfold par
  rw [dif_pos he]
  obtain ⟨a1, a2, a3⟩ := Classical.choose_spec he
  exact par_unique hF a1 h a2 hw a3 d

/-- A connected set `T` containing the root, with the root's code `c` pointing outside `T`. -/
structure Tree (F : SimpleGraph (Fin n)) (T : Finset (Fin n)) (r : Fin n) (c : ℕ) : Prop where
  acyc : F.IsAcyclic
  conn : FConn F T
  mem : r ∈ T
  code : c = 0 ∨ ∃ y : Fin n, y ∉ T ∧ c = y.val + 1

namespace Tree

variable {T : Finset (Fin n)} {c : ℕ}

lemma reach (h : Tree F T r c) {v : Fin n} (hv : v ∈ T) : F.Reachable r v := by
  obtain ⟨p, _⟩ := h.conn r h.mem v hv
  exact ⟨p⟩

lemma parent (h : Tree F T r c) {v : Fin n} (hv : v ∈ T) (hne : v ≠ r) :
    ∃ w ∈ T, F.Adj w v ∧ F.dist r w + 1 = F.dist r v ∧ par F r v = w := by
  obtain ⟨q, hq⟩ := h.conn r h.mem v hv
  have hp : (q.toPath : F.Walk r v).IsPath := q.toPath.2
  have hnil : ¬ (q.toPath : F.Walk r v).Nil := fun e => hne e.eq.symm
  have hadj := Walk.adj_penultimate hnil
  have hwm : (q.toPath : F.Walk r v).penultimate ∈ (q.toPath : F.Walk r v).support :=
    Walk.getVert_mem_support _ _
  obtain ⟨q', hq', e⟩ := adj_path h.acyc hadj hp hwm
  have hwT : (q.toPath : F.Walk r v).penultimate ∈ T :=
    hq _ (Walk.support_toPath_subset q hwm)
  have hd : F.dist r (q.toPath : F.Walk r v).penultimate + 1 = F.dist r v := by
    rw [← length_eq_dist h.acyc hq', ← length_eq_dist h.acyc hp]
    conv_rhs => rw [e]
    rw [Walk.length_concat]
  exact ⟨_, hwT, hadj, hd, par_eq h.acyc hadj (h.reach hwT) hd⟩

lemma dist_lt (h : Tree F T r c) {v : Fin n} (hv : v ∈ T) : F.dist r v < n := by
  obtain ⟨p, hp⟩ := exists_path (h.reach hv)
  rw [← length_eq_dist h.acyc hp]
  simpa using hp.length_lt

lemma pr_le (h : Tree F T r c) (hc : c ≤ n) {a : ℕ} (ha : a ∈ valSet T) : prF F r c a ≤ n := by
  obtain ⟨v, _, rfl⟩ := mem_valSet.1 ha
  rw [prF_val]
  split_ifs
  · exact hc
  · exact (par F r v).isLt

lemma dep_le (h : Tree F T r c) {a : ℕ} (ha : a ∈ valSet T) : depF F r a ≤ n := by
  obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
  rw [depF_val]
  exact (h.dist_lt hv).le

lemma rooted (h : Tree F T r c) : IsRooted (valSet T) r.val (prF F r c) (depF F r) := by
  refine ⟨val_mem_valSet.2 h.mem, by rw [depF_val, SimpleGraph.dist_self], ?_, ?_⟩
  · rw [prF_val, if_pos rfl]
    rcases h.code with e | ⟨y, hy, e⟩
    · exact Or.inl e
    · exact Or.inr ⟨y.val, fun m => hy (val_mem_valSet.1 m), e⟩
  · intro a ha hne
    obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
    have hvr : v ≠ r := fun e => hne (by rw [e])
    obtain ⟨w, hw, _, hd, hp⟩ := h.parent hv hvr
    refine ⟨w.val, val_mem_valSet.2 hw, ?_, ?_⟩
    · rw [prF_val, if_neg hvr, hp]
    · rw [depF_val, depF_val, hd]

/-- A connected subset of `T` is connected in the rooted tree. -/
lemma conn_of_fconn (h : Tree F T r c) {S : Finset (Fin n)} (hS : S ⊆ T) (hc : FConn F S)
    (hne : S.Nonempty) : Conn (prF F r c) (valSet S) := by
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image (fun v => F.dist r v) hne
  refine ⟨t.val, val_mem_valSet.2 ht, fun a ha hat => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
  have hvt : v ≠ t := fun e => hat (by rw [e])
  obtain ⟨q, hq⟩ := hc v hv t ht
  have hp : (q.toPath : F.Walk v t).IsPath := q.toPath.2
  have hsub : ∀ a ∈ (q.toPath : F.Walk v t).support, a ∈ S := fun a ha =>
    hq a (Walk.support_toPath_subset q ha)
  have hrv := h.reach (hS hv)
  cases e : (q.toPath : F.Walk v t) with
  | nil => exact absurd rfl hvt
  | @cons _ u _ hadj q' =>
    have huS : u ∈ S := hsub u (by rw [e, Walk.support_cons]; simp)
    rcases adj_dist h.acyc hadj hrv with d | d
    · have := down_path h.acyc _ hp hrv hadj q' e d
      have := hmin v hv
      omega
    · have hvr : v ≠ r := fun e => by
        rw [e, SimpleGraph.dist_self] at d
        omega
      refine ⟨u.val, val_mem_valSet.2 huS, ?_⟩
      rw [prF_val, if_neg hvr, par_eq h.acyc hadj.symm (h.reach (hS huS)) d.symm]

/-- A subset of `T` that is connected in the rooted tree is connected. -/
lemma fconn_of_conn (h : Tree F T r c) {S : Finset (Fin n)} (hS : S ⊆ T)
    (hc : Conn (prF F r c) (valSet S)) : FConn F S := by
  obtain ⟨t, ht, hpar⟩ := hc
  obtain ⟨t', ht', rfl⟩ := mem_valSet.1 ht
  refine conn_of_center t' (fun u => ?_)
  induction hd : F.dist r u using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    intro hu
    by_cases hut : u = t'
    · subst hut
      exact ⟨Walk.nil, by simpa using hu⟩
    · obtain ⟨p, hp, e⟩ := hpar u.val (val_mem_valSet.2 hu)
        (fun e => hut (Fin.val_injective e))
      obtain ⟨w, hw, rfl⟩ := mem_valSet.1 hp
      have hur : u ≠ r := by
        intro eur
        rw [prF_val, if_pos eur] at e
        rcases h.code with c0 | ⟨y, hy, cy⟩
        · omega
        · have : y = w := Fin.val_injective (by omega)
          exact hy (this ▸ hS hw)
      obtain ⟨w', _, hadj, hdist, hpe⟩ := h.parent (hS hu) hur
      rw [prF_val, if_neg hur, hpe] at e
      have : w' = w := Fin.val_injective (by omega)
      subst this
      obtain ⟨q, hq⟩ := ih (F.dist r w') (by omega) w' rfl hw
      refine ⟨.cons hadj.symm q, fun a ha => ?_⟩
      rw [Walk.support_cons] at ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hu
      · exact hq a ha

lemma pathFun (h : Tree F T r c) : IsPathFun (valSet T) (prF F r c) (pathF F) := by
  have ends : ∀ x ∈ T, ∀ y ∈ T, x ∈ pathVerts F x y ∧ y ∈ pathVerts F x y := by
    intro x hx y hy
    obtain ⟨q, _⟩ := h.conn x hx y hy
    exact ⟨mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.start_mem_support _⟩,
      mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.end_mem_support _⟩⟩
  have sub : ∀ x ∈ T, ∀ y ∈ T, pathVerts F x y ⊆ T := fun x hx y hy =>
    pathVerts_sub_conn h.acyc h.conn hx hy
  refine ⟨fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_,
    fun S hS hc a ha b hb => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact h.conn_of_fconn (sub x hx y hy) (conn_pathVerts h.acyc x y) ⟨x, (ends x hx y hy).1⟩
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact val_mem_valSet.2 (ends x hx y hy).1
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact val_mem_valSet.2 (ends x hx y hy).2
  · obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    exact Finset.image_subset_image (sub x hx y hy)
  · have hST : lift n S ⊆ T := fun v hv => val_mem_valSet.1 (hS (mem_lift.1 hv))
    have hSl : valSet (lift n S) = S := by
      ext z
      rw [mem_valSet]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact mem_lift.1 hv
      · intro hz
        exact ⟨⟨z, lt_of_mem_valSet (hS hz)⟩, mem_lift.2 hz, rfl⟩
    have hf : FConn F (lift n S) := h.fconn_of_conn hST (by rw [hSl]; exact hc)
    rw [← hSl] at ha hb
    obtain ⟨x, hx, rfl⟩ := mem_valSet.1 ha
    obtain ⟨y, hy, rfl⟩ := mem_valSet.1 hb
    rw [pathF_val]
    conv_rhs => rw [← hSl]
    exact Finset.image_subset_image (pathVerts_sub_conn h.acyc hf hx hy)

/-- The forest neighbours of a node of `T`, inside `T`, read off the parent codes. -/
lemma nbr (h : Tree F T r c) {a : Fin n} (ha : a ∈ T) (w : ℕ) :
    (∃ b ∈ T, b.val = w ∧ F.Adj a b) ↔
      (w ∈ valSet T ∧ prF F r c w = a.val + 1) ∨ (a ≠ r ∧ prF F r c a.val = w + 1) := by
  constructor
  · rintro ⟨b, hb, rfl, hab⟩
    rcases adj_dist h.acyc hab (h.reach ha) with d | d
    · left
      have hbr : b ≠ r := fun e => by rw [e, SimpleGraph.dist_self] at d; omega
      refine ⟨val_mem_valSet.2 hb, ?_⟩
      rw [prF_val, if_neg hbr, par_eq h.acyc hab (h.reach ha) d.symm]
    · right
      have har : a ≠ r := fun e => by rw [e, SimpleGraph.dist_self] at d; omega
      refine ⟨har, ?_⟩
      rw [prF_val, if_neg har, par_eq h.acyc hab.symm (h.reach hb) d.symm]
  · rintro (⟨hw, e⟩ | ⟨har, e⟩)
    · obtain ⟨b, hb, rfl⟩ := mem_valSet.1 hw
      have hbr : b ≠ r := by
        intro ebr
        rw [prF_val, if_pos ebr] at e
        rcases h.code with c0 | ⟨y, hy, cy⟩
        · omega
        · have : y = a := Fin.val_injective (by omega)
          exact hy (this ▸ ha)
      obtain ⟨w', _, hadj, _, hpe⟩ := h.parent hb hbr
      rw [prF_val, if_neg hbr, hpe] at e
      have : w' = a := Fin.val_injective (by omega)
      subst this
      exact ⟨b, hb, rfl, hadj⟩
    · obtain ⟨w', hw', hadj, _, hpe⟩ := h.parent ha har
      rw [prF_val, if_neg har, hpe] at e
      exact ⟨w', hw', by omega, hadj.symm⟩

end Tree

/-! ## Transferring the outcome -/

lemma lift_merged {Q : Finset (Finset ℕ)} {P : Finset ℕ} {PF : Finset (Fin n)}
    (hP : PF = lift n P) (hQ : ∀ R ∈ Q, ∀ a ∈ R, a < n) :
    (∀ R ∈ Q, (lift n R ∩ PF).Nonempty ↔ (R ∩ P).Nonempty) := by
  intro R hR
  subst hP
  constructor
  · rintro ⟨v, hv⟩
    rw [Finset.mem_inter, mem_lift, mem_lift] at hv
    exact ⟨v.val, Finset.mem_inter.2 hv⟩
  · rintro ⟨a, ha⟩
    rw [Finset.mem_inter] at ha
    exact ⟨⟨a, hQ R hR a ha.1⟩,
      Finset.mem_inter.2 ⟨mem_lift.2 ha.1, mem_lift.2 ha.2⟩⟩

lemma outcome_transfer {G F : SimpleGraph (Fin n)} {k : ℕ} {T : Finset (Fin n)}
    {adj : ℕ → List ℕ} {slk : ℕ → Prop} [DecidablePred slk] {Q : Finset (Finset ℕ)}
    (hF : F.IsAcyclic) (hT : FConn F T)
    (hadj : ∀ a ∈ T, ∀ b ∈ T, b.val ∈ adj a.val ↔ G.Adj a b)
    (hslk : ∀ v ∈ T, slk v.val ↔ Slack k F v)
    (h : Outcome adj (pathF F) (init (valSet T) slk) Q) :
    RegionOutcome G F k T (Q.image (lift n)) := by
  have hlt : ∀ R : Finset ℕ, R ⊆ valSet T → ∀ a ∈ R, a < n := fun R hR a ha =>
    lt_of_mem_valSet (hR ha)
  have inT : ∀ R : Finset ℕ, R ⊆ valSet T → ∀ v : Fin n, v.val ∈ R → v ∈ T := fun R hR v hv =>
    val_mem_valSet.1 (hR hv)
  have hinit : (init (valSet T) slk).image (lift n) = regionInit k F T := by
    ext S
    simp only [init, regionInit, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨R, ⟨a, ⟨ha, hs⟩, rfl⟩, rfl⟩
      obtain ⟨v, hv, rfl⟩ := mem_valSet.1 ha
      refine ⟨v, ⟨hv, (hslk v hv).1 hs⟩, ?_⟩
      ext w
      simp [lift, Fin.val_inj]
    · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
      refine ⟨{v.val}, ⟨v.val, ⟨val_mem_valSet.2 hv, (hslk v hv).2 hs⟩, rfl⟩, ?_⟩
      ext w
      simp [lift, Fin.val_inj]
  have hstep : ∀ Q1 Q2, (∀ R ∈ Q1, R ⊆ valSet T) → Step adj (pathF F) Q1 Q2 →
      (∀ R ∈ Q2, R ⊆ valSet T) ∧ RegionStep G F (Q1.image (lift n)) (Q2.image (lift n)) := by
    intro Q1 Q2 hinv ⟨x, y, R1, R2, h1, h2, hne, hx, hy, hxy, e⟩
    obtain ⟨x', hx', rfl⟩ := mem_valSet.1 (hinv R1 h1 hx)
    obtain ⟨y', hy', rfl⟩ := mem_valSet.1 (hinv R2 h2 hy)
    have hPT : pathVerts F x' y' ⊆ T := pathVerts_sub_conn hF hT hx' hy'
    rw [pathF_val] at e
    have hPV : valSet (pathVerts F x' y') ⊆ valSet T := Finset.image_subset_image hPT
    have hPl : pathVerts F x' y' = lift n (valSet (pathVerts F x' y')) := by
      ext v
      rw [mem_lift, val_mem_valSet]
    have hinter := lift_merged (Q := Q1) hPl (fun R hR => hlt R (hinv R hR))
    have hmer : merged Q1 (valSet (pathVerts F x' y')) ⊆ valSet T := by
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · obtain ⟨R, hR, haR⟩ := Finset.mem_biUnion.1 ha
        exact hinv R (Finset.mem_filter.1 hR).1 haR
      · exact hPV ha
    refine ⟨?_, x', y', lift n R1, lift n R2, Finset.mem_image_of_mem _ h1,
      Finset.mem_image_of_mem _ h2, fun c => hne (lift_inj (hlt R1 (hinv R1 h1))
        (hlt R2 (hinv R2 h2)) c), mem_lift.2 hx, mem_lift.2 hy, (hadj x' hx' y' hy').1 hxy, ?_⟩
    · intro R hR
      rw [e] at hR
      rcases Finset.mem_insert.1 hR with rfl | hR
      · exact hmer
      · exact hinv R (Finset.mem_filter.1 hR).1
    · have hfil : (Q1.image (lift n)).filter (fun R => (R ∩ pathVerts F x' y').Nonempty)
          = (Q1.filter fun R => (R ∩ valSet (pathVerts F x' y')).Nonempty).image (lift n) := by
        rw [Finset.filter_image]
        congr 1
        exact Finset.filter_congr (fun R hR => hinter R hR)
      have hfil' : (Q1.image (lift n)).filter (fun R => ¬ (R ∩ pathVerts F x' y').Nonempty)
          = (Q1.filter fun R => ¬ (R ∩ valSet (pathVerts F x' y')).Nonempty).image (lift n) := by
        rw [Finset.filter_image]
        congr 1
        exact Finset.filter_congr (fun R hR => not_congr (hinter R hR))
      rw [e, Finset.image_insert, hfil, hfil']
      congr 1
      ext v
      rw [mem_lift]
      unfold merged
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion,
        val_mem_valSet]
      simp only [id, Finset.mem_image]
      constructor
      · rintro (⟨R, hR, hv⟩ | hv)
        · exact Or.inl ⟨lift n R, ⟨R, hR, rfl⟩, mem_lift.2 hv⟩
        · exact Or.inr hv
      · rintro (⟨S, ⟨R, hR, rfl⟩, hv⟩ | hv)
        · exact Or.inl ⟨R, hR, mem_lift.1 hv⟩
        · exact Or.inr hv
  have hchain : ∀ Q', Relation.ReflTransGen (Step adj (pathF F)) (init (valSet T) slk) Q' →
      (∀ R ∈ Q', R ⊆ valSet T) ∧ Relation.ReflTransGen (RegionStep G F) (regionInit k F T)
        (Q'.image (lift n)) := by
    intro Q' hQ'
    induction hQ' with
    | refl =>
      refine ⟨fun R hR => ?_, by rw [hinit]⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      rw [Finset.singleton_subset_iff]
      exact (Finset.mem_filter.1 ha).1
    | tail _ hs ih =>
      obtain ⟨a, b⟩ := hstep _ _ ih.1 hs
      exact ⟨a, ih.2.tail b⟩
  obtain ⟨hinv, hreach⟩ := hchain Q h.1
  refine ⟨hreach, ?_⟩
  rintro ⟨Q', x, y, S1, S2, h1, h2, hne, hx, hy, hxy, _⟩
  obtain ⟨R1, hR1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨R2, hR2, rfl⟩ := Finset.mem_image.1 h2
  rw [mem_lift] at hx hy
  have hxT := inT R1 (hinv R1 hR1) x hx
  have hyT := inT R2 (hinv R2 hR2) y hy
  exact hne (by rw [h.2 x.val y.val R1 R2 hR1 hR2 hx hy ((hadj x hxT y hyT).2 hxy)])

/-! ## The output -/

end MinDegST.Reg
end

section
/-! Pure facts about the history with records: it only depends on the records of covered nodes, and
every covered node has a duplicate-free reduction tree inside its region. -/

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.Reg

variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ} {pr : ℕ → ℕ} {Q0 Q : Finset (Finset ℕ)}
variable {X Y A X' Y' A' : ℕ → ℕ}

theorem sub_step {Q : Finset (Finset ℕ)} {P R : Finset ℕ} (hR : R ∈ Q) :
    ∃ R' ∈ insert (merged Q P) (Q.filter fun R => ¬ (R ∩ P).Nonempty), R ⊆ R' := by
  by_cases h : (R ∩ P).Nonempty
  · refine ⟨_, Finset.mem_insert_self _ _, fun v hv => ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, h⟩, hv⟩)
  · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, h⟩), Finset.Subset.refl _⟩

theorem Hist.init_sub (h : Hist adj path pr Q0 X Y A Q) : ∀ R ∈ Q0, ∃ R' ∈ Q, R ⊆ R' := by
  induction h with
  | init => exact fun R hR => ⟨R, hR, Finset.Subset.refl _⟩
  | step Q x y R₁ R₂ _ _ _ _ _ _ _ _ ih =>
    intro R hR
    obtain ⟨R', hR', h1⟩ := ih R hR
    obtain ⟨R'', hR'', h2⟩ := sub_step (P := path x y) hR'
    exact ⟨R'', hR'', h1.trans h2⟩

theorem _root_.MinDegST.Red.RTree.unique {slk : ℕ → Prop} {X Y : ℕ → ℕ} {w : ℕ} {Z Z' : List ℕ}
    (h : RTree slk X Y w Z) (h' : RTree slk X Y w Z') : Z = Z' := by
  induction h generalizing Z' with
  | leaf w hs =>
    cases h' with
    | leaf => rfl
    | node _ _ _ hn => exact absurd hs hn
  | node w Zx Zy hn _ _ ihx ihy =>
    cases h' with
    | leaf _ hs => exact absurd hs hn
    | node _ Zx' Zy' _ hx hy => rw [ihx hx, ihy hy]

/-- Every covered node has a duplicate-free reduction tree inside its region, and the records
used by that tree point into the region. -/
theorem Hist.tree {T : Finset ℕ} {slk : ℕ → Prop} [DecidablePred slk]
    (hP : IsPathFun T pr path)
    (h : Hist adj path pr (MinDegST.Reg.init T slk) X Y A Q) :
    (∀ R ∈ Q, R ⊆ T) ∧ (∀ R ∈ Q, ∀ S ∈ Q, ∀ v, v ∈ R → v ∈ S → R = S) ∧
    ∀ R ∈ Q, ∀ w ∈ R, ∃ Z, RTree slk X Y w Z ∧ Z.Nodup ∧
      ∀ z ∈ Z, z ∈ R ∧ (¬ slk z → X z ∈ R ∧ Y z ∈ R ∧ A z ∈ R) := by
  induction h with
  | init =>
    have mem : ∀ R ∈ MinDegST.Reg.init T slk, ∃ a ∈ T, slk a ∧ R = {a} := by
      intro R hR
      unfold MinDegST.Reg.init at hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, rfl⟩
    refine ⟨fun R hR => ?_, fun R hR S hS v h1 h2 => ?_, fun R hR w hw => ?_⟩
    · obtain ⟨a, ha, _, rfl⟩ := mem R hR
      simpa using ha
    · obtain ⟨a, _, _, rfl⟩ := mem R hR
      obtain ⟨b, _, _, rfl⟩ := mem S hS
      rw [Finset.mem_singleton] at h1 h2
      rw [← h1, ← h2]
    · obtain ⟨a, _, hs, rfl⟩ := mem R hR
      rw [Finset.mem_singleton] at hw
      subst hw
      refine ⟨[w], .leaf w hs, List.nodup_singleton _, fun z hz => ?_⟩
      rw [List.mem_singleton] at hz
      subst hz
      exact ⟨Finset.mem_singleton_self _, fun h => absurd hs h⟩
  | step Q x y R₁ R₂ hh h1 h2 h12 hx hy hxy hrec ih =>
    obtain ⟨sub, disj, tr⟩ := ih
    have hxT := sub R₁ h1 hx
    have hyT := sub R₂ h2 hy
    have hPT := hP.sub x hxT y hyT
    have hxP := hP.left x hxT y hyT
    have hyP := hP.right x hxT y hyT
    have meet1 : (R₁ ∩ path x y).Nonempty := ⟨x, Finset.mem_inter.2 ⟨hx, hxP⟩⟩
    have meet2 : (R₂ ∩ path x y).Nonempty := ⟨y, Finset.mem_inter.2 ⟨hy, hyP⟩⟩
    have inM : ∀ R ∈ Q, (R ∩ path x y).Nonempty → R ⊆ merged Q (path x y) := by
      intro R hR hm v hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, hm⟩, hv⟩)
    have Mmem : ∀ v ∈ merged Q (path x y),
        (∃ R ∈ Q, (R ∩ path x y).Nonempty ∧ v ∈ R) ∨ v ∈ path x y := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨R, hR, hvR⟩ := Finset.mem_biUnion.1 hv
        exact Or.inl ⟨R, (Finset.mem_filter.1 hR).1, (Finset.mem_filter.1 hR).2, hvR⟩
      · exact Or.inr hv
    have apart : ∀ S ∈ Q, ¬ (S ∩ path x y).Nonempty → ∀ v ∈ S, v ∉ merged Q (path x y) := by
      intro S hS hn v hvS hvM
      rcases Mmem v hvM with ⟨R, hR, hm, hvR⟩ | hvP
      · exact hn (disj R hR S hS v hvR hvS ▸ hm)
      · exact hn ⟨v, Finset.mem_inter.2 ⟨hvS, hvP⟩⟩
    refine ⟨fun R hR => ?_, fun R hR S hS v hvR hvS => ?_, fun R hR w hw => ?_⟩
    · rcases Finset.mem_insert.1 hR with rfl | hR
      · intro v hv
        rcases Mmem v hv with ⟨R', hR', _, hvR⟩ | hvP
        · exact sub R' hR' hvR
        · exact hPT hvP
      · exact sub R (Finset.mem_filter.1 hR).1
    · rcases Finset.mem_insert.1 hR with e1 | hR <;> rcases Finset.mem_insert.1 hS with e2 | hS
      · rw [e1, e2]
      · exact absurd (e1 ▸ hvR) (apart S (Finset.mem_filter.1 hS).1 (Finset.mem_filter.1 hS).2 v hvS)
      · exact absurd (e2 ▸ hvS) (apart R (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2 v hvR)
      · exact disj R (Finset.mem_filter.1 hR).1 S (Finset.mem_filter.1 hS).1 v hvR hvS
    · rcases Finset.mem_insert.1 hR with rfl | hR
      swap
      · exact tr R (Finset.mem_filter.1 hR).1 w hw
      have up : ∀ R ∈ Q, (R ∩ path x y).Nonempty → ∀ z ∈ R, ∃ Z, RTree slk X Y z Z ∧ Z.Nodup ∧
          ∀ a ∈ Z, a ∈ R ∧ (¬ slk a → X a ∈ merged Q (path x y) ∧ Y a ∈ merged Q (path x y) ∧
            A a ∈ merged Q (path x y)) := by
        intro R hR hm z hz
        obtain ⟨Z, a, b, c⟩ := tr R hR z hz
        refine ⟨Z, a, b, fun q hq => ⟨(c q hq).1, fun hs => ?_⟩⟩
        obtain ⟨d, e, f⟩ := (c q hq).2 hs
        exact ⟨inM R hR hm d, inM R hR hm e, inM R hR hm f⟩
      by_cases hold : ∃ R ∈ Q, (R ∩ path x y).Nonempty ∧ w ∈ R
      · obtain ⟨R, hR, hm, hwR⟩ := hold
        obtain ⟨Z, a, b, c⟩ := up R hR hm w hwR
        exact ⟨Z, a, b, fun q hq => ⟨inM R hR hm (c q hq).1, (c q hq).2⟩⟩
      have hwP : w ∈ path x y := (Mmem w hw).resolve_left hold
      have hnew : ∀ R ∈ Q, w ∉ R := fun R hR hwR =>
        hold ⟨R, hR, ⟨w, Finset.mem_inter.2 ⟨hwR, hwP⟩⟩, hwR⟩
      obtain ⟨rX, rY, rA, _⟩ := hrec w hwP hnew
      have hns : ¬ slk w := by
        intro hs
        have : ({w} : Finset ℕ) ∈ MinDegST.Reg.init T slk := by
          unfold MinDegST.Reg.init
          exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hPT hwP, hs⟩, rfl⟩
        obtain ⟨R', hR', hsub⟩ := hh.init_sub _ this
        exact hnew R' hR' (hsub (Finset.mem_singleton_self _))
      obtain ⟨Zx, ax, bx, cx⟩ := up R₁ h1 meet1 x hx
      obtain ⟨Zy, ay, by', cy⟩ := up R₂ h2 meet2 y hy
      refine ⟨w :: (Zx ++ Zy), .node w Zx Zy hns (rX ▸ ax) (rY ▸ ay), ?_, fun q hq => ?_⟩
      · rw [List.nodup_cons, List.nodup_append]
        refine ⟨fun h => ?_, bx, by', fun a ha b hb e => ?_⟩
        · rcases List.mem_append.1 h with h | h
          · exact hnew R₁ h1 (cx w h).1
          · exact hnew R₂ h2 (cy w h).1
        · exact h12 (disj R₁ h1 R₂ h2 a (cx a ha).1 (e ▸ (cy b hb).1))
      · rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨hw, fun _ => ⟨?_, ?_, Finset.mem_union_right _ rA⟩⟩
          · rw [rX]; exact inM R₁ h1 meet1 hx
          · rw [rY]; exact inM R₂ h2 meet2 hy
        · rcases List.mem_append.1 hq with hq | hq
          · exact ⟨inM R₁ h1 meet1 (cx q hq).1, (cx q hq).2⟩
          · exact ⟨inM R₂ h2 meet2 (cy q hq).1, (cy q hq).2⟩

end MinDegST.Red
end

section
/-! Lemma 14.4, graph theory: applying the swaps of a reduction tree lowers the degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Classical

namespace MinDegST.Red

open MinDegST.AddOne MinDegST.Reg SimpleGraph

variable {n : ℕ}

def Del (slk : ℕ → Prop) (A : ℕ → ℕ) (Z : List ℕ) (a b : ℕ) : Prop :=
  ∃ z ∈ Z, ¬ slk z ∧ ((a = z ∧ b = A z) ∨ (b = z ∧ a = A z))

def Add (slk : ℕ → Prop) (X Y : ℕ → ℕ) (Z : List ℕ) (a b : ℕ) : Prop :=
  ∃ z ∈ Z, ¬ slk z ∧ ((a = X z ∧ b = Y z) ∨ (b = X z ∧ a = Y z))

theorem Del.symm {slk : ℕ → Prop} {A : ℕ → ℕ} {Z : List ℕ} {a b : ℕ} (h : Del slk A Z a b) :
    Del slk A Z b a := by
  obtain ⟨z, hz, hs, h⟩ := h
  exact ⟨z, hz, hs, h.symm⟩

theorem Add.symm {slk : ℕ → Prop} {X Y : ℕ → ℕ} {Z : List ℕ} {a b : ℕ} (h : Add slk X Y Z a b) :
    Add slk X Y Z b a := by
  obtain ⟨z, hz, hs, h⟩ := h
  exact ⟨z, hz, hs, h.symm⟩

/-- Apply the swaps of the nodes of `Z`. -/
def edit (slk : ℕ → Prop) (X Y A : ℕ → ℕ) (H : SimpleGraph (Fin n)) (Z : List ℕ) :
    SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((H.Adj a b ∧ ¬ Del slk A Z a.val b.val) ∨ Add slk X Y Z a.val b.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun c => ⟨c.1.symm, fun d => c.2 d.symm⟩) Add.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem edit_adj {slk : ℕ → Prop} {X Y A : ℕ → ℕ} {H : SimpleGraph (Fin n)} {Z : List ℕ}
    {a b : Fin n} : (edit slk X Y A H Z).Adj a b ↔
      a ≠ b ∧ ((H.Adj a b ∧ ¬ Del slk A Z a.val b.val) ∨ Add slk X Y Z a.val b.val) := Iff.rfl

/-- All records used by `Z` lie in `R`. -/
def Inside (slk : ℕ → Prop) (X Y A : ℕ → ℕ) (R : Finset ℕ) (Z : List ℕ) : Prop :=
  ∀ z ∈ Z, z ∈ R ∧ (¬ slk z → X z ∈ R ∧ Y z ∈ R ∧ A z ∈ R)

variable {slk : ℕ → Prop} {X Y A : ℕ → ℕ} {R : Finset ℕ} {Z : List ℕ} {H : SimpleGraph (Fin n)}

theorem Inside.del (h : Inside slk X Y A R Z) {a b : ℕ} (d : Del slk A Z a b) : a ∈ R ∧ b ∈ R := by
  obtain ⟨z, hz, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := d
  · exact ⟨e1 ▸ (h z hz).1, e2 ▸ ((h z hz).2 hs).2.2⟩
  · exact ⟨e2 ▸ ((h z hz).2 hs).2.2, e1 ▸ (h z hz).1⟩

theorem Inside.add (h : Inside slk X Y A R Z) {a b : ℕ} (d : Add slk X Y Z a b) :
    a ∈ R ∧ b ∈ R := by
  obtain ⟨z, hz, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := d
  · exact ⟨e1 ▸ ((h z hz).2 hs).1, e2 ▸ ((h z hz).2 hs).2.1⟩
  · exact ⟨e2 ▸ ((h z hz).2 hs).2.1, e1 ▸ ((h z hz).2 hs).1⟩

theorem Inside.adj_iff (h : Inside slk X Y A R Z) {a b : Fin n} (hn : ¬ (a.val ∈ R ∧ b.val ∈ R)) :
    (edit slk X Y A H Z).Adj a b ↔ H.Adj a b := by
  rw [edit_adj]
  constructor
  · rintro ⟨_, h1 | h1⟩
    · exact h1.1
    · exact absurd (h.add h1) hn
  · exact fun h1 => ⟨h1.ne, Or.inl ⟨h1, fun d => hn (h.del d)⟩⟩

/-- Connected within `M`. -/
def RIn (H : SimpleGraph (Fin n)) (M : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∃ p : H.Walk a b, ∀ v ∈ p.support, v ∈ M

variable {M M' : Finset (Fin n)} {a b c : Fin n}

theorem RIn.refl (h : a ∈ M) : RIn H M a a := ⟨.nil, by simpa using h⟩

theorem RIn.symm (h : RIn H M a b) : RIn H M b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun v hv => hp v (by simpa using hv)⟩

theorem RIn.trans (h : RIn H M a b) (h' : RIn H M b c) : RIn H M a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, fun v hv => (Walk.mem_support_append_iff _ _ |>.1 hv).elim (hp v) (hq v)⟩

theorem RIn.adj (h : H.Adj a b) (ha : a ∈ M) (hb : b ∈ M) : RIn H M a b :=
  ⟨.cons h .nil, by simp [ha, hb]⟩

theorem RIn.mono {H' : SimpleGraph (Fin n)} (h : RIn H M a b) (hH : H ≤ H') (hM : M ⊆ M') :
    RIn H' M' a b := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.mapLe hH, fun v hv => hM (hp v ?_)⟩
  rwa [Walk.support_mapLe_eq_support] at hv

/-- Walks of `F` inside `M` can be replaced edge by edge. -/
theorem rin_of_walk {F : SimpleGraph (Fin n)} (h : ∀ u ∈ M, ∀ v ∈ M, F.Adj u v → RIn H M u v) :
    ∀ {a b : Fin n} (p : F.Walk a b), (∀ v ∈ p.support, v ∈ M) → RIn H M a b := by
  intro a b p
  induction p with
  | nil => exact fun hp => .refl (hp _ (by simp))
  | @cons u v w e q ih =>
    intro hp
    have hu : u ∈ M := hp u (by simp)
    have hq : ∀ x ∈ q.support, x ∈ M := fun x hx => hp x (by simp [hx])
    exact (h u hu v (hq v q.start_mem_support) e).trans (ih hq)

theorem fconn_replace {F : SimpleGraph (Fin n)} (hM : FConn F M)
    (h : ∀ u ∈ M, ∀ v ∈ M, F.Adj u v → RIn H M u v) : FConn H M := fun u hu v hv => by
  obtain ⟨p, hp⟩ := hM u hu v hv
  exact rin_of_walk h p hp

/-! ## Degrees -/

theorem deg_ncard (H : SimpleGraph (Fin n)) (v : Fin n) : deg H v = {u | H.Adj v u}.ncard := by
  unfold deg
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext u
  simp

theorem deg_del {H : SimpleGraph (Fin n)} {w a : Fin n} (h : H.Adj w a) (v : Fin n) :
    deg (H.deleteEdges {s(w, a)}) v + (if v = w ∨ v = a then 1 else 0) = deg H v := by
  rw [deg_ncard, deg_ncard]
  have hne : w ≠ a := h.ne
  have adj : ∀ u, (H.deleteEdges {s(w, a)}).Adj v u ↔
      H.Adj v u ∧ ¬ (v = w ∧ u = a) ∧ ¬ (v = a ∧ u = w) := by
    intro u
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, not_or]
  by_cases h1 : v = w
  · have : {u | (H.deleteEdges {s(w, a)}).Adj v u} = {u | H.Adj v u} \ {a} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, adj]
      have : v ≠ a := h1 ▸ hne
      tauto
    rw [this, if_pos (Or.inl h1), Set.ncard_sdiff_singleton_add_one (h1 ▸ h)]
  by_cases h2 : v = a
  · have : {u | (H.deleteEdges {s(w, a)}).Adj v u} = {u | H.Adj v u} \ {w} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, adj]
      tauto
    rw [this, if_pos (Or.inr h2), Set.ncard_sdiff_singleton_add_one (h2 ▸ h.symm)]
  rw [if_neg (by tauto), Nat.add_zero]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, adj]
  tauto

theorem deg_add {H : SimpleGraph (Fin n)} {x y : Fin n} (h : ¬ H.Adj x y) (hne : x ≠ y)
    (v : Fin n) : deg (H ⊔ edge x y) v = deg H v + (if v = x ∨ v = y then 1 else 0) := by
  rw [deg_ncard, deg_ncard]
  have adj : ∀ u, (H ⊔ edge x y).Adj v u ↔
      H.Adj v u ∨ (v = x ∧ u = y) ∨ (v = y ∧ u = x) := by
    intro u
    rw [sup_adj, edge_adj]
    constructor
    · rintro (c | ⟨c, _⟩)
      exacts [Or.inl c, Or.inr c]
    · rintro (c | ⟨e1, e2⟩ | ⟨e1, e2⟩)
      · exact Or.inl c
      · exact Or.inr ⟨Or.inl ⟨e1, e2⟩, by rw [e1, e2]; exact hne⟩
      · exact Or.inr ⟨Or.inr ⟨e1, e2⟩, by rw [e1, e2]; exact hne.symm⟩
  by_cases h1 : v = x
  · have : {u | (H ⊔ edge x y).Adj v u} = insert y {u | H.Adj v u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, adj]
      have : v ≠ y := h1 ▸ hne
      tauto
    rw [this, if_pos (Or.inl h1), Set.ncard_insert_of_notMem (by rw [h1]; exact h)]
  by_cases h2 : v = y
  · have : {u | (H ⊔ edge x y).Adj v u} = insert x {u | H.Adj v u} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, adj]
      tauto
    rw [this, if_pos (Or.inr h2),
      Set.ncard_insert_of_notMem (by rw [h2]; exact fun c : H.Adj y x => h c.symm)]
  rw [if_neg (by tauto), Nat.add_zero]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, adj]
  tauto

/-! ## The induction over the history -/

/-- The added edges are edges of `G` outside `F`, pairwise distinct. -/
def AddOK (slk : ℕ → Prop) [DecidablePred slk] (X Y : ℕ → ℕ) (G F : SimpleGraph (Fin n))
    (Z : List ℕ) : Prop :=
  (∀ z ∈ Z, ¬ slk z → ∀ a b : Fin n, a.val = X z → b.val = Y z → G.Adj a b ∧ ¬ F.Adj a b) ∧
  ((Z.filter fun z => ¬ slk z).map fun z => s(X z, Y z)).Nodup

def Good (slk : ℕ → Prop) (X Y A : ℕ → ℕ) (G F : SimpleGraph (Fin n)) (k : ℕ) (R : Finset ℕ)
    (w : ℕ) (Z : List ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin n), H ≤ G → H.IsAcyclic →
    (∀ a b : Fin n, a.val ∈ R → b.val ∈ R → (H.Adj a b ↔ F.Adj a b)) →
    (∀ a : Fin n, a.val ∈ R → deg H a = deg F a) → (∀ a, deg H a ≤ k + 1) →
    edit slk X Y A H Z ≤ G ∧ (edit slk X Y A H Z).IsAcyclic ∧
    FConn (edit slk X Y A H Z) (lift n R) ∧
    (∀ v : Fin n, v.val = w → deg (edit slk X Y A H Z) v ≤ k) ∧
    (∀ a, deg (edit slk X Y A H Z) a ≤ k + 1) ∧
    (∀ a : Fin n, a.val ∉ R → deg (edit slk X Y A H Z) a = deg H a)

theorem edit_slack [DecidablePred slk] {w : ℕ} (hs : slk w) (H : SimpleGraph (Fin n)) :
    edit slk X Y A H [w] = H := by
  ext a b
  rw [edit_adj]
  have h1 : ¬ Del slk A [w] a.val b.val := by
    rintro ⟨z, hz, hn, _⟩
    rw [List.mem_singleton] at hz
    exact hn (hz ▸ hs)
  have h2 : ¬ Add slk X Y [w] a.val b.val := by
    rintro ⟨z, hz, hn, _⟩
    rw [List.mem_singleton] at hz
    exact hn (hz ▸ hs)
  exact ⟨fun ⟨_, c⟩ => c.elim And.left (fun d => absurd d h2),
    fun c => ⟨c.ne, Or.inl ⟨c, h1⟩⟩⟩

theorem history [DecidablePred slk] {G F : SimpleGraph (Fin n)} {k : ℕ} {C : Finset (Fin n)}
    {r : Fin n} {adj : ℕ → List ℕ} {Q : Finset (Finset ℕ)}
    (hFG : F ≤ G) (hfeas : ∀ v, deg F v ≤ k + 1) (tree : Tree F C r 0)
    (hadj : ∀ a ∈ C, ∀ b ∈ C, (b.val ∈ adj a.val ↔ G.Adj a b))
    (hslk : ∀ v ∈ C, (slk v.val ↔ deg F v ≤ k))
    (h : Hist adj (pathF F) (prF F r 0) (MinDegST.Reg.init (valSet C) slk) X Y A Q) :
    ∀ R ∈ Q, FConn F (lift n R) ∧ ∀ w ∈ R, ∀ Z, RTree slk X Y w Z →
      AddOK slk X Y G F Z ∧ Good slk X Y A G F k R w Z := by
  induction h with
  | init =>
    intro R hR
    obtain ⟨a, ha, hs, rfl⟩ : ∃ a ∈ valSet C, slk a ∧ R = {a} := by
      unfold MinDegST.Reg.init at hR
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2, rfl⟩
    have han : a < n := lt_of_mem_valSet ha
    have hl : lift n {a} = {⟨a, han⟩} := by
      ext v
      rw [mem_lift, Finset.mem_singleton, Finset.mem_singleton, Fin.ext_iff]
    have hconn : ∀ H : SimpleGraph (Fin n), FConn H (lift n {a}) := by
      intro H u hu v hv
      rw [hl, Finset.mem_singleton] at hu hv
      rw [hu, hv]
      exact RIn.refl (by rw [hl]; exact Finset.mem_singleton_self _)
    refine ⟨hconn F, fun w hw Z hZ => ?_⟩
    rw [Finset.mem_singleton] at hw
    subst hw
    have e : Z = [w] := hZ.unique (.leaf _ hs)
    subst e
    refine ⟨⟨fun z hz hn => absurd hs (by rw [List.mem_singleton] at hz; exact hz ▸ hn),
      by simp [hs]⟩, fun H hHG hHa hag hdeg hfe => ?_⟩
    rw [edit_slack hs]
    refine ⟨hHG, hHa, hconn H, fun v hv => ?_, hfe, fun _ _ => rfl⟩
    have hvC : v ∈ C := by
      rw [← val_mem_valSet, hv]; exact ha
    rw [hdeg v (by rw [hv]; exact Finset.mem_singleton_self _)]
    exact (hslk v hvC).1 (hv ▸ hs)
  | step Q x y R₁ R₂ hh h1 h2 h12 hx hy hxy hrec ih =>
    obtain ⟨sub, disj, tr⟩ := hh.tree tree.pathFun
    have hxT := sub R₁ h1 hx
    have hyT := sub R₂ h2 hy
    obtain ⟨x', hx'C, hx'⟩ := mem_valSet.1 hxT
    obtain ⟨y', hy'C, hy'⟩ := mem_valSet.1 hyT
    subst hx' hy'
    have ePath : pathF F x'.val y'.val = valSet (pathVerts F x' y') := pathF_val _ _
    have hPC : pathVerts F x' y' ⊆ C := pathVerts_sub_conn tree.acyc tree.conn hx'C hy'C
    intro R hR
    rcases Finset.mem_insert.1 hR with rfl | hR
    swap
    · exact ih R (Finset.mem_filter.1 hR).1
    obtain ⟨P, hP⟩ : ∃ P, P = pathF F x'.val y'.val := ⟨_, rfl⟩
    rw [← hP]
    have hPT : P ⊆ valSet C := by
      rw [hP, ePath]; exact Finset.image_subset_image hPC
    have hxP : x'.val ∈ P := by
      rw [hP]; exact tree.pathFun.left _ hxT _ hyT
    have hyP : y'.val ∈ P := by
      rw [hP]; exact tree.pathFun.right _ hxT _ hyT
    have meet1 : (R₁ ∩ P).Nonempty := ⟨_, Finset.mem_inter.2 ⟨hx, hxP⟩⟩
    have meet2 : (R₂ ∩ P).Nonempty := ⟨_, Finset.mem_inter.2 ⟨hy, hyP⟩⟩
    have inM : ∀ S ∈ Q, (S ∩ P).Nonempty → S ⊆ merged Q P := by
      intro S hS hm v hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨hS, hm⟩, hv⟩)
    have PM : P ⊆ merged Q P := Finset.subset_union_right
    have Mmem : ∀ v ∈ merged Q P, (∃ S ∈ Q, (S ∩ P).Nonempty ∧ v ∈ S) ∨ v ∈ P := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hv
        exact Or.inl ⟨S, (Finset.mem_filter.1 hS).1, (Finset.mem_filter.1 hS).2, hvS⟩
      · exact Or.inr hv
    have MT : merged Q P ⊆ valSet C := by
      intro v hv
      rcases Mmem v hv with ⟨S, hS, _, hvS⟩ | hvP
      · exact sub S hS hvS
      · exact hPT hvP
    -- the merged set is connected in `F`
    have Pconn : ∀ a b : Fin n, a.val ∈ P → b.val ∈ P → RIn F (lift n (merged Q P)) a b := by
      intro a b ha hb
      rw [hP, ePath, val_mem_valSet] at ha hb
      refine RIn.mono (M := pathVerts F x' y') (conn_pathVerts tree.acyc x' y' a ha b hb) le_rfl
        (fun v hv => mem_lift.2 (PM ?_))
      rw [hP, ePath]; exact val_mem_valSet.2 hv
    have Fconn : FConn F (lift n (merged Q P)) := by
      have toP : ∀ u ∈ lift n (merged Q P), ∃ p : Fin n, p.val ∈ P ∧
          RIn F (lift n (merged Q P)) u p := by
        intro u hu
        rcases Mmem u.val (mem_lift.1 hu) with ⟨S, hS, hm, huS⟩ | huP
        · obtain ⟨q, hq⟩ := hm
          rw [Finset.mem_inter] at hq
          have hqn : q < n := lt_of_mem_valSet (sub S hS hq.1)
          refine ⟨⟨q, hqn⟩, hq.2, ?_⟩
          have : RIn F (lift n S) u ⟨q, hqn⟩ :=
            (ih S hS).1 u (mem_lift.2 huS) _ (mem_lift.2 hq.1)
          exact this.mono le_rfl (fun v hv => mem_lift.2
            (inM S hS ⟨q, Finset.mem_inter.2 hq⟩ (mem_lift.1 hv)))
        · exact ⟨u, huP, .refl hu⟩
      intro u hu v hv
      obtain ⟨p, hp, c1⟩ := toP u hu
      obtain ⟨q, hq, c2⟩ := toP v hv
      exact (c1.trans (Pconn p q hp hq)).trans c2.symm
    refine ⟨Fconn, fun w hw Z hZ => ?_⟩
    by_cases hold : ∃ S ∈ Q, (S ∩ P).Nonempty ∧ w ∈ S
    · -- an old node
      obtain ⟨S, hS, hm, hwS⟩ := hold
      obtain ⟨Z', hZ', _, hin⟩ := tr S hS w hwS
      have eZ : Z = Z' := hZ.unique hZ'
      rw [← eZ] at hin
      replace hin : Inside slk X Y A S Z := hin
      obtain ⟨ok, good⟩ := (ih S hS).2 w hwS Z hZ
      have SM := inM S hS hm
      refine ⟨ok, fun H hHG hHa hag hdeg hfe => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := good H hHG hHa
        (fun a b ha hb => hag a b (SM ha) (SM hb)) (fun a ha => hdeg a (SM ha)) hfe
      refine ⟨g1, g2, ?_, g4, g5, fun a ha => g6 a (fun c => ha (SM c))⟩
      refine fconn_replace Fconn (fun u hu v hv e => ?_)
      by_cases c : u.val ∈ S ∧ v.val ∈ S
      · have : RIn (edit slk X Y A H Z) (lift n S) u v :=
          g3 u (mem_lift.2 c.1) v (mem_lift.2 c.2)
        exact this.mono le_rfl (fun z hz => mem_lift.2 (SM (mem_lift.1 hz)))
      · exact .adj ((hin.adj_iff c).2 ((hag u v (mem_lift.1 hu) (mem_lift.1 hv)).2 e)) hu hv
    -- a newly covered node
    have hwP : w ∈ P := (Mmem w hw).resolve_left hold
    have hnew : ∀ S ∈ Q, w ∉ S := fun S hS hwS =>
      hold ⟨S, hS, ⟨w, Finset.mem_inter.2 ⟨hwS, hwP⟩⟩, hwS⟩
    have hw1 := hnew R₁ h1
    have hw2 := hnew R₂ h2
    obtain ⟨rX, rY, rA, rpr⟩ := hrec w (hP ▸ hwP) hnew
    rw [← hP] at rA
    have hns : ¬ slk w := by
      intro hs
      have : ({w} : Finset ℕ) ∈ MinDegST.Reg.init (valSet C) slk := by
        unfold MinDegST.Reg.init
        exact Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hPT hwP, hs⟩, rfl⟩
      obtain ⟨S, hS, hsub⟩ := hh.init_sub _ this
      exact hnew S hS (hsub (Finset.mem_singleton_self _))
    obtain ⟨w', hw'C, hw'⟩ := mem_valSet.1 (hPT hwP)
    obtain ⟨a', ha'C, ha'⟩ := mem_valSet.1 (hPT rA)
    subst hw'
    have hwa : F.Adj w' a' := by
      refine (SimpleGraph.adj_comm _ _ _).1 ?_
      rw [← ha'] at rpr
      have key : ∃ z ∈ C, z.val = a'.val ∧ F.Adj w' z := by
        refine (tree.nbr hw'C a'.val).2 ?_
        rcases rpr with e | e
        · refine Or.inr ⟨fun c => ?_, e⟩
          rw [prF_val, if_pos c] at e
          omega
        · exact Or.inl ⟨val_mem_valSet.2 ha'C, e⟩
      obtain ⟨z, _, ez, hz⟩ := key
      have : z = a' := Fin.val_injective ez
      exact (this ▸ hz).symm
    -- the two sub-reductions
    cases hZ with
    | leaf _ hs => exact absurd hs hns
    | node _ Zx Zy _ hZx hZy =>
    rw [rX] at hZx
    rw [rY] at hZy
    obtain ⟨Zx', tx, _, inx⟩ := tr R₁ h1 _ hx
    obtain ⟨Zy', ty, _, iny⟩ := tr R₂ h2 _ hy
    rw [← hZx.unique tx] at inx
    rw [← hZy.unique ty] at iny
    replace inx : Inside slk X Y A R₁ Zx := inx
    replace iny : Inside slk X Y A R₂ Zy := iny
    obtain ⟨okx, goodx⟩ := (ih R₁ h1).2 _ hx Zx hZx
    obtain ⟨oky, goody⟩ := (ih R₂ h2).2 _ hy Zy hZy
    have M1 := inM R₁ h1 meet1
    have M2 := inM R₂ h2 meet2
    have d12 : ∀ z, z ∈ R₁ → z ∉ R₂ := fun z a b => h12 (disj R₁ h1 R₂ h2 z a b)
    have hxyG : G.Adj x' y' := (hadj x' hx'C y' hy'C).1 hxy
    have hxy' : x' ≠ y' := hxyG.ne
    have hwx : w' ≠ x' := fun e => hw1 (by rw [e]; exact hx)
    have hwy : w' ≠ y' := fun e => hw2 (by rw [e]; exact hy)
    have hnF : ¬ F.Adj x' y' := by
      intro e
      have hp : (Walk.cons e Walk.nil : F.Walk x' y').IsPath := by
        rw [Walk.cons_isPath_iff]
        exact ⟨Walk.IsPath.nil, by simpa using e.ne⟩
      have := hwP
      rw [hP, ePath, val_mem_valSet, mem_pathVerts] at this
      obtain ⟨q, hq, hwq⟩ := this
      have := path_sub_walk tree.acyc hq (q := Walk.cons e Walk.nil) _ hwq
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at this
      rcases this with c | c
      exacts [hwx c, hwy c]
    -- the added edges
    have ok : AddOK slk X Y G F (w'.val :: (Zx ++ Zy)) := by
      have crossG : ∀ a b : Fin n, a.val = X w'.val → b.val = Y w'.val →
          G.Adj a b ∧ ¬ F.Adj a b := by
        intro a b ea eb
        have e1 : a = x' := Fin.val_injective (ea.trans rX)
        have e2 : b = y' := Fin.val_injective (eb.trans rY)
        rw [e1, e2]
        exact ⟨hxyG, hnF⟩
      refine ⟨fun z hz hs => ?_, ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact crossG
        rcases List.mem_append.1 hz with hz | hz
        · exact okx.1 z hz hs
        · exact oky.1 z hz hs
      · rw [List.filter_cons_of_pos (by simpa using hns), List.map_cons, List.filter_append,
          List.map_append, List.nodup_cons, List.nodup_append]
        have inR : ∀ (S : Finset ℕ) (Zs : List ℕ), Inside slk X Y A S Zs → ∀ e ∈
            (Zs.filter fun z => ¬ slk z).map (fun z => s(X z, Y z)), ∀ v ∈ e, v ∈ S := by
          intro S Zs hin e he v hv
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
          rw [List.mem_filter] at hz
          have := (hin z hz.1).2 (of_decide_eq_true hz.2)
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          exacts [this.1, this.2.1]
        refine ⟨fun c => ?_, okx.2, oky.2, fun e he e' he' ee => ?_⟩
        · rw [rX, rY] at c
          rcases List.mem_append.1 c with c | c
          · exact d12 _ (inR _ _ inx _ c y'.val (Sym2.mem_mk_right _ _)) hy
          · exact d12 _ hx (inR _ _ iny _ c x'.val (Sym2.mem_mk_left _ _))
        · rw [← ee] at he'
          induction e using Sym2.ind with
          | _ u v =>
            exact d12 u (inR _ _ inx _ he u (Sym2.mem_mk_left _ _))
              (inR _ _ iny _ he' u (Sym2.mem_mk_left _ _))
    refine ⟨ok, fun H hHG hHa hag hdeg hfe => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := goodx H hHG hHa
      (fun a b ha hb => hag a b (M1 ha) (M1 hb)) (fun a ha => hdeg a (M1 ha)) hfe
    obtain ⟨H1, eH1⟩ : ∃ H1, H1 = edit slk X Y A H Zx := ⟨_, rfl⟩
    rw [← eH1] at a1 a2 a3 a4 a5 a6
    have ag1 : ∀ a b : Fin n, ¬ (a.val ∈ R₁ ∧ b.val ∈ R₁) → (H1.Adj a b ↔ H.Adj a b) :=
      fun a b c => eH1 ▸ inx.adj_iff c
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := goody H1 a1 a2
      (fun a b ha hb => (ag1 a b (fun c => d12 _ c.1 ha)).trans (hag a b (M2 ha) (M2 hb)))
      (fun a ha => (a6 a (fun c => d12 _ c ha)).trans (hdeg a (M2 ha))) a5
    obtain ⟨H2, eH2⟩ : ∃ H2, H2 = edit slk X Y A H1 Zy := ⟨_, rfl⟩
    rw [← eH2] at b1 b2 b3 b4 b5 b6
    have ag2 : ∀ a b : Fin n, ¬ (a.val ∈ R₂ ∧ b.val ∈ R₂) → (H2.Adj a b ↔ H1.Adj a b) :=
      fun a b c => eH2 ▸ iny.adj_iff c
    -- `H₂` agrees with `F` outside the two regions
    have agF : ∀ a b : Fin n, a.val ∈ merged Q P → b.val ∈ merged Q P →
        ¬ (a.val ∈ R₁ ∧ b.val ∈ R₁) → ¬ (a.val ∈ R₂ ∧ b.val ∈ R₂) →
        (H2.Adj a b ↔ F.Adj a b) :=
      fun a b ha hb c1 c2 => (ag2 a b c2).trans ((ag1 a b c1).trans (hag a b ha hb))
    have hwM : w'.val ∈ merged Q P := PM hwP
    have haM : a'.val ∈ merged Q P := PM (ha' ▸ rA)
    have h2wa : H2.Adj w' a' := (agF w' a' hwM haM (fun c => hw1 c.1) (fun c => hw2 c.1)).2 hwa
    obtain ⟨J, eJ⟩ : ∃ J, J = H2.deleteEdges {s(w', a')} := ⟨_, rfl⟩
    have hbridge : ¬ J.Reachable w' a' := by
      have := (isAcyclic_iff_forall_adj_isBridge.1 b2) h2wa
      rw [isBridge_iff] at this
      rw [eJ]
      exact this
    have JofH2 : ∀ a b : Fin n, H2.Adj a b → a ≠ w' → b ≠ w' → J.Adj a b := by
      intro a b e na nb
      rw [eJ, deleteEdges_adj]
      refine ⟨e, fun c => ?_⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at c
      rcases c with ⟨c, _⟩ | ⟨_, c⟩
      exacts [na c, nb c]
    -- inside a sub-region, paths avoid `w`
    have subJ : ∀ (S : Finset ℕ), w'.val ∉ S → S ⊆ merged Q P → FConn H2 (lift n S) →
        ∀ u v : Fin n, u.val ∈ S → v.val ∈ S → RIn J (lift n (merged Q P)) u v := by
      intro S hwS SM hc u v hu hv
      have c : RIn H2 (lift n S) u v := hc u (mem_lift.2 hu) v (mem_lift.2 hv)
      refine RIn.mono (M := lift n S) ?_ le_rfl (fun z hz => mem_lift.2 (SM (mem_lift.1 hz)))
      obtain ⟨p, hp⟩ := c
      refine rin_of_walk (F := H2) (M := lift n S) (H := J) (fun s hs t ht e => ?_) p hp
      refine .adj (JofH2 s t e (fun c => hwS ?_) (fun c => hwS ?_)) hs ht
      · rw [← c]; exact mem_lift.1 hs
      · rw [← c]; exact mem_lift.1 ht
    have c3 : FConn H2 (lift n R₁) := by
      refine fconn_replace a3 (fun u hu v hv e => ?_)
      exact .adj ((ag2 u v (fun c => d12 _ (mem_lift.1 hu) c.1)).2 e) hu hv
    have edgeJ : ∀ u ∈ lift n (merged Q P), ∀ v ∈ lift n (merged Q P), F.Adj u v →
        s(u, v) ≠ s(w', a') → RIn J (lift n (merged Q P)) u v := by
      intro u hu v hv e ne
      by_cases c1 : u.val ∈ R₁ ∧ v.val ∈ R₁
      · exact subJ R₁ hw1 M1 c3 u v c1.1 c1.2
      by_cases c2 : u.val ∈ R₂ ∧ v.val ∈ R₂
      · exact subJ R₂ hw2 M2 b3 u v c2.1 c2.2
      refine .adj ?_ hu hv
      rw [eJ, deleteEdges_adj]
      exact ⟨(agF u v (mem_lift.1 hu) (mem_lift.1 hv) c1 c2).2 e, ne⟩
    have xM : x' ∈ lift n (merged Q P) := mem_lift.2 (M1 hx)
    have yM : y' ∈ lift n (merged Q P) := mem_lift.2 (M2 hy)
    have wM : w' ∈ lift n (merged Q P) := mem_lift.2 hwM
    have aM : a' ∈ lift n (merged Q P) := mem_lift.2 haM
    -- the `F`-path from `x` to `y` splits at the edge `wa`
    have split : (RIn J (lift n (merged Q P)) x' w' ∧ RIn J (lift n (merged Q P)) a' y') ∨
        (RIn J (lift n (merged Q P)) x' a' ∧ RIn J (lift n (merged Q P)) w' y') := by
      have haP : a' ∈ pathVerts F x' y' := by
        rw [← val_mem_valSet, ← ePath, ← hP, ha']; exact rA
      have hwP' : w' ∈ pathVerts F x' y' := by
        rw [← val_mem_valSet, ← ePath, ← hP]; exact hwP
      obtain ⟨p, hp, hwp⟩ := mem_pathVerts.1 hwP'
      have hap : a' ∈ p.support := by
        obtain ⟨p2, hp2, h2'⟩ := mem_pathVerts.1 haP
        exact path_sub_walk tree.acyc hp2 _ h2'
      have pM : ∀ v ∈ p.support, v ∈ lift n (merged Q P) := by
        intro v hv
        refine mem_lift.2 (PM ?_)
        rw [hP, ePath, val_mem_valSet]
        exact mem_pathVerts.2 ⟨p, hp, hv⟩
      have walkJ : ∀ {u v : Fin n} (q : F.Walk u v), (∀ z ∈ q.support, z ∈ p.support) →
          s(w', a') ∉ q.edges → RIn J (lift n (merged Q P)) u v := by
        intro u v q
        induction q with
        | nil => exact fun hs _ => .refl (pM _ (hs _ (by simp)))
        | @cons u v t e q ihq =>
          intro hs hne
          rw [Walk.edges_cons, List.mem_cons, not_or] at hne
          have hu := pM u (hs u (by simp))
          have hv := pM v (hs v (by simp))
          exact (edgeJ u hu v hv e (Ne.symm hne.1)).trans
            (ihq (fun z hz => hs z (by simp [hz])) hne.2)
      have he : s(w', a') ∈ p.edges := by
        by_contra hc
        have q : (F.deleteEdges {s(w', a')}).Walk x' y' :=
          p.toDeleteEdges {s(w', a')} (fun e he c => by
            rw [Set.mem_singleton_iff] at c
            exact hc (c ▸ he))
        have hb := (isAcyclic_iff_forall_adj_isBridge.1 tree.acyc) hwa
        rw [isBridge_iff] at hb
        apply hb
        have r1 : ∀ z ∈ p.support, (F.deleteEdges {s(w', a')}).Reachable x' z := by
          intro z hz
          refine ⟨(p.takeUntil z hz).toDeleteEdges {s(w', a')} (fun e he c => ?_)⟩
          rw [Set.mem_singleton_iff] at c
          exact hc (c ▸ p.edges_takeUntil_subset hz he)
        exact (r1 w' hwp).symm.trans (r1 a' hap)
      have nd := hp.isTrail.edges_nodup
      have hsplit := p.take_spec hwp
      have hmem : a' ∈ (p.takeUntil w' hwp).support ∨ a' ∈ (p.dropUntil w' hwp).support := by
        rw [← Walk.mem_support_append_iff, hsplit]; exact hap
      have subT := p.support_takeUntil_subset hwp
      have subD := p.support_dropUntil_subset hwp
      have ndsup := hp.support_nodup
      have once : ∀ z, z ∈ (p.takeUntil w' hwp).support → z ∈ (p.dropUntil w' hwp).support →
          z = w' := by
        intro z z1 z2
        by_contra hz
        have : p.support = (p.takeUntil w' hwp).support
            ++ (p.dropUntil w' hwp).support.tail := by
          conv_lhs => rw [← hsplit]
          rw [Walk.support_append]
        rw [this, List.nodup_append] at ndsup
        have z3 : z ∈ (p.dropUntil w' hwp).support.tail := by
          rw [Walk.support_eq_cons] at z2
          exact (List.mem_cons.1 z2).resolve_left hz
        exact ndsup.2.2 z z1 z z3 rfl
      have hne : a' ≠ w' := hwa.ne'
      have noeT : ∀ {u v : Fin n} (q : F.Walk u v), a' ∉ q.support → s(w', a') ∉ q.edges :=
        fun q h c => h (q.snd_mem_support_of_mem_edges c)
      have noeW : ∀ {u v : Fin n} (q : F.Walk u v), w' ∉ q.support → s(w', a') ∉ q.edges :=
        fun q h c => h (q.fst_mem_support_of_mem_edges c)
      rcases hmem with hmem | hmem
      · -- `a` comes before `w`
        refine Or.inr ⟨?_, ?_⟩
        · have s1 := (p.takeUntil w' hwp).take_spec hmem
          refine walkJ ((p.takeUntil w' hwp).takeUntil a' hmem)
            (fun z hz => subT ((p.takeUntil w' hwp).support_takeUntil_subset hmem hz))
            (noeW _ (fun c => ?_))
          exact Walk.endpoint_notMem_support_takeUntil (hp.takeUntil hwp) hmem hne.symm c
        · refine walkJ (p.dropUntil w' hwp) (fun z hz => subD hz) (noeT _ (fun c => ?_))
          exact hne (once a' hmem c)
      · -- `w` comes before `a`
        refine Or.inl ⟨?_, ?_⟩
        · refine walkJ (p.takeUntil w' hwp) (fun z hz => subT hz) (noeT _ (fun c => ?_))
          exact hne (once a' c hmem)
        · refine walkJ ((p.dropUntil w' hwp).dropUntil a' hmem)
            (fun z hz => subD ((p.dropUntil w' hwp).support_dropUntil_subset hmem hz))
            (noeW _ (fun c => ?_))
          have nd2 := (hp.dropUntil hwp).support_nodup
          have s2 := (p.dropUntil w' hwp).take_spec hmem
          rw [← s2, Walk.support_append, List.nodup_append] at nd2
          have c1 : w' ∈ ((p.dropUntil w' hwp).takeUntil a' hmem).support :=
            Walk.start_mem_support _
          have c2 : w' ∈ ((p.dropUntil w' hwp).dropUntil a' hmem).support.tail := by
            rw [Walk.support_eq_cons] at c
            exact (List.mem_cons.1 c).resolve_left hne.symm
          exact nd2.2.2 w' c1 w' c2 rfl
    have hnxy : ¬ J.Reachable x' y' := by
      intro c
      apply hbridge
      rcases split with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · obtain ⟨p1, _⟩ := s1
        obtain ⟨p2, _⟩ := s2
        exact (Reachable.symm ⟨p1⟩).trans (c.trans (Reachable.symm ⟨p2⟩))
      · obtain ⟨p1, _⟩ := s1
        obtain ⟨p2, _⟩ := s2
        exact (Reachable.trans ⟨p2⟩ c.symm).trans ⟨p1⟩
    have hJxy : ¬ J.Adj x' y' := fun c => hnxy c.reachable
    -- the graph after the last swap
    have dwv : ∀ u v : Fin n, Del slk A [w'.val] u.val v.val ↔ s(u, v) = s(w', a') := by
      intro u v
      unfold Del
      simp only [List.mem_singleton, exists_eq_left, Sym2.eq_iff, ← ha', Fin.val_inj]
      constructor
      · rintro ⟨_, h | ⟨e1, e2⟩⟩
        exacts [Or.inl h, Or.inr ⟨e2, e1⟩]
      · rintro (h | ⟨e1, e2⟩)
        exacts [⟨hns, Or.inl h⟩, ⟨hns, Or.inr ⟨e2, e1⟩⟩]
    have awv : ∀ u v : Fin n, Add slk X Y [w'.val] u.val v.val ↔ s(u, v) = s(x', y') := by
      intro u v
      unfold Add
      simp only [List.mem_singleton, exists_eq_left, Sym2.eq_iff, rX, rY, Fin.val_inj]
      constructor
      · rintro ⟨_, h | ⟨e1, e2⟩⟩
        exacts [Or.inl h, Or.inr ⟨e2, e1⟩]
      · rintro (h | ⟨e1, e2⟩)
        exacts [⟨hns, Or.inl h⟩, ⟨hns, Or.inr ⟨e2, e1⟩⟩]
    have e3 : edit slk X Y A H2 [w'.val] = J ⊔ edge x' y' := by
      ext u v
      rw [edit_adj, dwv, awv, sup_adj, edge_adj, eJ, deleteEdges_adj, Set.mem_singleton_iff,
        Sym2.eq_iff (z := x')]
      constructor
      · rintro ⟨ne, c | c⟩
        exacts [Or.inl c, Or.inr ⟨c, ne⟩]
      · rintro (c | ⟨c, ne⟩)
        exacts [⟨c.1.ne, Or.inl c⟩, ⟨ne, Or.inr c⟩]
    have ecomp : edit slk X Y A H (w'.val :: (Zx ++ Zy)) = edit slk X Y A H2 [w'.val] := by
      ext u v
      have dsplit : Del slk A (w'.val :: (Zx ++ Zy)) u.val v.val ↔
          Del slk A [w'.val] u.val v.val ∨ Del slk A Zx u.val v.val ∨
            Del slk A Zy u.val v.val := by
        unfold Del
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_and_right,
          exists_or]
      have asplit : Add slk X Y (w'.val :: (Zx ++ Zy)) u.val v.val ↔
          Add slk X Y [w'.val] u.val v.val ∨ Add slk X Y Zx u.val v.val ∨
            Add slk X Y Zy u.val v.val := by
        unfold Add
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_and_right,
          exists_or]
      have x1 : Add slk X Y Zx u.val v.val → ¬ Del slk A Zy u.val v.val := fun p q =>
        d12 _ (inx.add p).1 (iny.del q).1
      have x2 : Add slk X Y Zx u.val v.val ∨ Add slk X Y Zy u.val v.val →
          ¬ Del slk A [w'.val] u.val v.val := by
        intro p q
        rw [dwv, Sym2.eq_iff] at q
        have : u.val ∈ R₁ ∧ v.val ∈ R₁ ∨ u.val ∈ R₂ ∧ v.val ∈ R₂ :=
          p.imp inx.add iny.add
        rcases q with ⟨e, _⟩ | ⟨_, e⟩
        · rw [e] at this
          rcases this with c | c
          exacts [hw1 c.1, hw2 c.1]
        · rw [e] at this
          rcases this with c | c
          exacts [hw1 c.2, hw2 c.2]
      rw [edit_adj, edit_adj, eH2, edit_adj, eH1, edit_adj, dsplit, asplit]
      constructor
      · rintro ⟨ne, c⟩
        refine ⟨ne, ?_⟩
        rcases c with ⟨c, nd⟩ | c | c | c
        · rw [not_or, not_or] at nd
          exact Or.inl ⟨⟨ne, Or.inl ⟨⟨ne, Or.inl ⟨c, nd.2.1⟩⟩, nd.2.2⟩⟩, nd.1⟩
        · exact Or.inr c
        · exact Or.inl ⟨⟨ne, Or.inl ⟨⟨ne, Or.inr c⟩, x1 c⟩⟩, x2 (Or.inl c)⟩
        · exact Or.inl ⟨⟨ne, Or.inr c⟩, x2 (Or.inr c)⟩
      · rintro ⟨ne, ⟨⟨_, c⟩, nw⟩ | c⟩
        · refine ⟨ne, ?_⟩
          rcases c with ⟨⟨_, c⟩, ny⟩ | c
          · rcases c with ⟨c, nx⟩ | c
            · exact Or.inl ⟨c, by rw [not_or, not_or]; exact ⟨nw, nx, ny⟩⟩
            · exact Or.inr (Or.inr (Or.inl c))
          · exact Or.inr (Or.inr (Or.inr c))
        · exact ⟨ne, Or.inr (Or.inl c)⟩
    rw [ecomp, e3]
    -- degrees
    have degJ : ∀ v, deg J v + (if v = w' ∨ v = a' then 1 else 0) = deg H2 v := by
      intro v; rw [eJ]; exact deg_del h2wa v
    have degK : ∀ v, deg (J ⊔ edge x' y') v + (if v = w' ∨ v = a' then 1 else 0)
        = deg H2 v + (if v = x' ∨ v = y' then 1 else 0) := by
      intro v
      rw [deg_add hJxy hxy', ← degJ v]
      omega
    have dx : deg H2 x' ≤ k := by
      rw [b6 x' (fun c => d12 _ hx c)]
      exact a4 x' rfl
    have dy : deg H2 y' ≤ k := b4 y' rfl
    have dw : deg H2 w' = k + 1 := by
      rw [b6 w' hw2, a6 w' hw1, hdeg w' hwM]
      have h1' := hfeas w'
      have h2' : ¬ deg F w' ≤ k := fun c => hns ((hslk w' hw'C).2 c)
      omega
    have outx : ∀ v : Fin n, v.val ∉ merged Q P → ¬ (v = w' ∨ v = a') ∧ ¬ (v = x' ∨ v = y') := by
      intro v hv
      refine ⟨?_, ?_⟩
      · rintro (e | e)
        exacts [hv (e ▸ hwM), hv (e ▸ haM)]
      · rintro (e | e)
        exacts [hv (e ▸ M1 hx), hv (e ▸ M2 hy)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine sup_le (le_trans (eJ ▸ deleteEdges_le _) b1) (fun u v e => ?_)
      rw [edge_adj] at e
      rcases e.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact hxyG
      · rw [e1, e2]; exact hxyG.symm
    · exact IsAcyclic.sup_edge_of_not_reachable hnxy
        (b2.anti (eJ ▸ deleteEdges_le _))
    · have up : ∀ u v, RIn J (lift n (merged Q P)) u v →
          RIn (J ⊔ edge x' y') (lift n (merged Q P)) u v :=
        fun u v c => c.mono le_sup_left (Finset.Subset.refl _)
      have xy : RIn (J ⊔ edge x' y') (lift n (merged Q P)) x' y' :=
        .adj (Or.inr (by rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hxy'⟩)) xM yM
      have wa : RIn (J ⊔ edge x' y') (lift n (merged Q P)) w' a' := by
        rcases split with ⟨s1, s2⟩ | ⟨s1, s2⟩
        · exact ((up _ _ s1).symm.trans xy).trans (up _ _ s2).symm
        · exact ((up _ _ s2).trans xy.symm).trans (up _ _ s1)
      refine fconn_replace Fconn (fun u hu v hv e => ?_)
      by_cases c : s(u, v) = s(w', a')
      · rcases Sym2.eq_iff.1 c with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]; exact wa
        · rw [e1, e2]; exact wa.symm
      · exact up _ _ (edgeJ u hu v hv e c)
    · intro v hv
      have ev : v = w' := Fin.val_injective hv
      have := degK v
      rw [ev, if_pos (Or.inl rfl), if_neg (fun c => c.elim hwx hwy), dw] at this
      rw [ev]
      omega
    · intro v
      have h' := degK v
      have := b5 v
      by_cases c : v = x' ∨ v = y'
      · have : deg H2 v ≤ k := by
          rcases c with e | e <;> rw [e]
          exacts [dx, dy]
        rw [if_pos c] at h'
        omega
      · rw [if_neg c] at h'
        omega
    · intro v hv
      obtain ⟨o1, o2⟩ := outx v hv
      have h' := degK v
      rw [if_neg o1, if_neg o2] at h'
      rw [Nat.add_zero, Nat.add_zero] at h'
      rw [h', b6 v (fun c => hv (M2 c)), a6 v (fun c => hv (M1 c))]

end MinDegST.Red
end

section
/-! Lemma 14.4. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Classical

namespace MinDegST.Red

open MinDegST.AddOne MinDegST.Reg SimpleGraph CongruencyTU

variable {n : ℕ} {G F : SimpleGraph (Fin n)} {k : ℕ}

/-! ## Rerunning the region procedure on a final region -/

structure RegInv (F : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (Q : Finset (Finset (Fin n))) : Prop where
  ok : ∀ R ∈ Q, R ⊆ T ∧ FConn F R ∧ R.Nonempty
  disj : ∀ R ∈ Q, ∀ S ∈ Q, ∀ v, v ∈ R → v ∈ S → R = S

theorem RegInv.init (T : Finset (Fin n)) : RegInv F T (regionInit k F T) := by
  have mem : ∀ R ∈ regionInit k F T, ∃ a ∈ T, R = {a} := by
    intro R hR
    unfold regionInit at hR
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨a, (Finset.mem_filter.1 ha).1, rfl⟩
  refine ⟨fun R hR => ?_, fun R hR S hS v h1 h2 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := mem R hR
    refine ⟨by simpa using ha, fun u hu v hv => ?_, Finset.singleton_nonempty _⟩
    rw [Finset.mem_singleton] at hu hv
    rw [hu, hv]
    exact ⟨.nil, by simp⟩
  · obtain ⟨a, _, rfl⟩ := mem R hR
    obtain ⟨b, _, rfl⟩ := mem S hS
    rw [Finset.mem_singleton] at h1 h2
    rw [← h1, ← h2]

theorem step_mono {Q Q' : Finset (Finset (Fin n))} (h : RegionStep G F Q Q') :
    ∀ R ∈ Q, ∃ R' ∈ Q', R ⊆ R' := by
  obtain ⟨x, y, R1, R2, _, _, _, _, _, _, rfl⟩ := h
  intro R hR
  by_cases h : (R ∩ pathVerts F x y).Nonempty
  · refine ⟨_, Finset.mem_insert_self _ _, fun v hv => ?_⟩
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨R, Finset.mem_filter.2 ⟨hR, h⟩, hv⟩)
  · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, h⟩), Finset.Subset.refl _⟩

theorem star_mono {Q Q' : Finset (Finset (Fin n))}
    (h : Relation.ReflTransGen (RegionStep G F) Q Q') : ∀ R ∈ Q, ∃ R' ∈ Q', R ⊆ R' := by
  induction h with
  | refl => exact fun R hR => ⟨R, hR, Finset.Subset.refl _⟩
  | tail _ s ih =>
    intro R hR
    obtain ⟨R', hR', h1⟩ := ih R hR
    obtain ⟨R'', hR'', h2⟩ := step_mono s R' hR'
    exact ⟨R'', hR'', h1.trans h2⟩

theorem step_inv {T : Finset (Fin n)} (hF : F.IsAcyclic) (hT : FConn F T)
    {Q Q' : Finset (Finset (Fin n))} (I : RegInv F T Q) (h : RegionStep G F Q Q') :
    RegInv F T Q' := by
  obtain ⟨x, y, R1, R2, h1, h2, _, hx, hy, _, rfl⟩ := h
  have hxT := (I.ok R1 h1).1 hx
  have hyT := (I.ok R2 h2).1 hy
  obtain ⟨P, hP⟩ : ∃ P, P = pathVerts F x y := ⟨_, rfl⟩
  rw [← hP]
  have PT : P ⊆ T := hP ▸ pathVerts_sub_conn hF hT hxT hyT
  have Pc : FConn F P := hP ▸ conn_pathVerts hF x y
  have xP : x ∈ P := by
    obtain ⟨q, _⟩ := hT x hxT y hyT
    exact hP ▸ mem_pathVerts.2 ⟨q.toPath, q.toPath.2, Walk.start_mem_support _⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (Q.filter fun R => (R ∩ P).Nonempty).biUnion id ∪ P := ⟨_, rfl⟩
  rw [← hM]
  have inM : ∀ S ∈ Q, (S ∩ P).Nonempty → S ⊆ M := by
    intro S hS hm v hv
    rw [hM]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨hS, hm⟩, hv⟩)
  have PM : P ⊆ M := hM ▸ Finset.subset_union_right
  have Mmem : ∀ v ∈ M, (∃ S ∈ Q, (S ∩ P).Nonempty ∧ v ∈ S) ∨ v ∈ P := by
    intro v hv
    rw [hM] at hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.1 hv
      exact Or.inl ⟨S, (Finset.mem_filter.1 hS).1, (Finset.mem_filter.1 hS).2, hvS⟩
    · exact Or.inr hv
  have Mc : FConn F M := by
    have toP : ∀ u ∈ M, ∃ p ∈ P, RIn F M u p := by
      intro u hu
      rcases Mmem u hu with ⟨S, hS, hm, huS⟩ | huP
      · obtain ⟨q, hq⟩ := hm
        rw [Finset.mem_inter] at hq
        refine ⟨q, hq.2, ?_⟩
        have : RIn F S u q := (I.ok S hS).2.1 u huS q hq.1
        exact this.mono le_rfl (inM S hS ⟨q, Finset.mem_inter.2 hq⟩)
      · exact ⟨u, huP, .refl hu⟩
    intro u hu v hv
    obtain ⟨p, hp, c1⟩ := toP u hu
    obtain ⟨q, hq, c2⟩ := toP v hv
    have c3 : RIn F P p q := Pc p hp q hq
    exact (c1.trans (c3.mono le_rfl PM)).trans c2.symm
  have apart : ∀ S ∈ Q, ¬ (S ∩ P).Nonempty → ∀ v ∈ S, v ∉ M := by
    intro S hS hn v hvS hvM
    rcases Mmem v hvM with ⟨R, hR, hm, hvR⟩ | hvP
    · exact hn (I.disj R hR S hS v hvR hvS ▸ hm)
    · exact hn ⟨v, Finset.mem_inter.2 ⟨hvS, hvP⟩⟩
  refine ⟨fun R hR => ?_, fun R hR S hS v hvR hvS => ?_⟩
  · rcases Finset.mem_insert.1 hR with rfl | hR
    · refine ⟨fun v hv => ?_, Mc, ⟨x, PM xP⟩⟩
      rcases Mmem v hv with ⟨S, hS, _, hvS⟩ | hvP
      · exact (I.ok S hS).1 hvS
      · exact PT hvP
    · exact I.ok R (Finset.mem_filter.1 hR).1
  · rcases Finset.mem_insert.1 hR with e1 | hR <;> rcases Finset.mem_insert.1 hS with e2 | hS
    · rw [e1, e2]
    · exact absurd (e1 ▸ hvR) (apart S (Finset.mem_filter.1 hS).1 (Finset.mem_filter.1 hS).2 v hvS)
    · exact absurd (e2 ▸ hvS) (apart R (Finset.mem_filter.1 hR).1 (Finset.mem_filter.1 hR).2 v hvR)
    · exact I.disj R (Finset.mem_filter.1 hR).1 S (Finset.mem_filter.1 hS).1 v hvR hvS

theorem star_inv {T : Finset (Fin n)} (hF : F.IsAcyclic) (hT : FConn F T)
    {Q : Finset (Finset (Fin n))}
    (h : Relation.ReflTransGen (RegionStep G F) (regionInit k F T) Q) : RegInv F T Q := by
  induction h with
  | refl => exact .init T
  | tail _ s ih => exact step_inv hF hT ih s

/-! ## The theorem -/

end MinDegST.Red
end

section
/-! Lemma 13.2: forest counting and the Fürer–Raghavachari argument. -/

set_option autoImplicit false

open Classical

namespace MinDegST.F13

open MinDegST.AddOne SimpleGraph

variable {V : Type*} [Fintype V] {J K H : SimpleGraph V} {x y a b : V}

theorem reach_sup_edge (h : (J ⊔ edge x y).Reachable a b) :
    J.Reachable a b ∨ (J.Reachable a x ∧ J.Reachable y b) ∨
      (J.Reachable a y ∧ J.Reachable x b) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl .rfl
  | @cons u v w e q ih =>
    rw [sup_adj, edge_adj] at e
    rcases e with e | ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, _⟩
    · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (e.reachable.trans h)
      · exact Or.inr (Or.inl ⟨e.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨e.reachable.trans h1, h2⟩)
    · rw [e1]
      rw [e2] at ih
      rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (Or.inl ⟨.rfl, h⟩)
      · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
      · exact Or.inl h2
    · rw [e1]
      rw [e2] at ih
      rcases ih with h | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inr (Or.inr ⟨.rfl, h⟩)
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨.rfl, h2⟩)

/-- Joining two components by an edge lowers the number of components by one. -/
theorem card_comp_sup_edge (h : ¬ J.Reachable x y) :
    Nat.card (J ⊔ edge x y).ConnectedComponent + 1 = Nat.card J.ConnectedComponent := by
  have hxy : x ≠ y := fun e => h (e ▸ .rfl)
  obtain ⟨K, hK⟩ : ∃ K, K = J ⊔ edge x y := ⟨_, rfl⟩
  have le : J ≤ K := hK ▸ le_sup_left
  have Kxy : K.Reachable x y := by
    refine Adj.reachable ?_
    rw [hK, sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy⟩
  rw [← hK]
  let f : {c : J.ConnectedComponent // c ≠ J.connectedComponentMk y} → K.ConnectedComponent :=
    fun c => c.1.map (Hom.ofLE le)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ e
      induction c using ConnectedComponent.ind with
      | _ u =>
        induction d using ConnectedComponent.ind with
        | _ v =>
          change K.connectedComponentMk u = K.connectedComponentMk v at e
          rw [ConnectedComponent.eq] at e
          rw [hK] at e
          refine Subtype.ext (ConnectedComponent.sound ?_)
          rcases reach_sup_edge e with r | ⟨_, r⟩ | ⟨r, _⟩
          · exact r
          · exact absurd (ConnectedComponent.sound r.symm) hd
          · exact absurd (ConnectedComponent.sound r) hc
    · intro d
      induction d using ConnectedComponent.ind with
      | _ v =>
        by_cases c : J.connectedComponentMk v = J.connectedComponentMk y
        · refine ⟨⟨J.connectedComponentMk x, fun e => h (ConnectedComponent.exact e)⟩, ?_⟩
          change K.connectedComponentMk x = K.connectedComponentMk v
          rw [ConnectedComponent.eq]
          exact Kxy.trans ((ConnectedComponent.exact c).symm.mono le)
        · exact ⟨⟨_, c⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij)]
  have : Finite J.ConnectedComponent := inferInstance
  have := Fintype.ofFinite J.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have : 0 < Fintype.card J.ConnectedComponent :=
    Fintype.card_pos_iff.2 ⟨J.connectedComponentMk y⟩
  omega

theorem sup_delete {H : SimpleGraph V} {a b : V} (h : H.Adj a b) :
    H.deleteEdges {s(a, b)} ⊔ edge a b = H := by
  ext u v
  rw [sup_adj, deleteEdges_adj, edge_adj, Set.mem_singleton_iff]
  constructor
  · rintro (c | ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, _⟩)
    · exact c.1
    · rw [e1, e2]; exact h
    · rw [e1, e2]; exact h.symm
  · intro c
    by_cases e : s(u, v) = s(a, b)
    · exact Or.inr ⟨Sym2.eq_iff.1 e, c.ne⟩
    · exact Or.inl ⟨c, e⟩

/-- A forest has `#vertices = #edges + #components`. -/
theorem forest_card (H : SimpleGraph V) (hH : H.IsAcyclic) :
    H.edgeSet.ncard + Nat.card H.ConnectedComponent = Fintype.card V := by
  induction hm : H.edgeSet.ncard generalizing H with
  | zero =>
    have e : H = ⊥ := by
      rw [← edgeSet_eq_empty]
      exact (Set.ncard_eq_zero (Set.toFinite _)).1 hm
    have : Function.Bijective (H.connectedComponentMk) := by
      refine ⟨fun a b h => ?_, fun c => c.exists_rep⟩
      have := ConnectedComponent.exact h
      rw [e, reachable_bot] at this
      exact this
    rw [Nat.zero_add, ← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_eq_fintype_card]
  | succ m ih =>
    have ne : H.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨e, he⟩ := ne
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he
      have br := (isAcyclic_iff_forall_adj_isBridge.1 hH) hab
      rw [isBridge_iff] at br
      have hc := card_comp_sup_edge br
      rw [sup_delete hab] at hc
      have hm' : (H.deleteEdges {s(a, b)}).edgeSet.ncard = m := by
        rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he, hm]
        omega
      have := ih (H.deleteEdges {s(a, b)}) (hH.anti (deleteEdges_le _)) hm'
      omega

/-! ## Counting -/

variable {n : ℕ}

theorem deg_eq_sum (H : SimpleGraph (Fin n)) (v : Fin n) :
    deg H v = ∑ e ∈ H.edgeFinset, if v ∈ e then 1 else 0 := by
  have e1 : deg H v = H.degree v := by
    unfold deg
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp
  rw [e1, ← card_incidenceFinset_eq_degree, ← Finset.card_filter]
  congr 1
  ext e
  rw [mem_incidenceFinset, Finset.mem_filter, mem_edgeFinset]
  rfl

/-- `|E| + |E(H[B])| = |E(H[Bᶜ])| + ∑_{v∈B} deg v`. -/
theorem edge_split (H : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    H.edgeFinset.card + (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ B).card
      = (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∉ B).card + ∑ v ∈ B, deg H v := by
  have : ∑ v ∈ B, deg H v = ∑ e ∈ H.edgeFinset, ∑ v ∈ B, if v ∈ e then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun v _ => deg_eq_sum H v)
  rw [this, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e he => ?_)
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by
      rw [mem_edgeFinset] at he
      exact H.ne_of_adj he
    have s : (∑ v ∈ B, if v ∈ s(a, b) then 1 else 0)
        = (if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) := by
      have : ∀ v, (if v ∈ s(a, b) then 1 else 0)
          = (if v = a then 1 else 0) + (if v = b then (1 : ℕ) else 0) := by
        intro v
        simp only [Sym2.mem_iff]
        by_cases h1 : v = a
        · subst h1; simp [hab]
        · simp [h1]
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [s]
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    by_cases h1 : a ∈ B <;> by_cases h2 : b ∈ B <;> simp [h1, h2]

/-- The graph with only the edges inside `B`. -/
def within (H : SimpleGraph (Fin n)) (B : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := H.Adj a b ∧ a ∈ B ∧ b ∈ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem within_le (H : SimpleGraph (Fin n)) (B : Finset (Fin n)) : within H B ≤ H :=
  fun _ _ h => h.1

theorem within_edges (H : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    (within H B).edgeSet.ncard = (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ B).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeSet, Finset.coe_filter, mem_edgeFinset, Set.mem_ofPred_eq, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq]
    exact Iff.rfl

theorem within_forest {H : SimpleGraph (Fin n)} (hH : H.IsAcyclic) {B : Finset (Fin n)}
    (hB : B.Nonempty) : (within H B).edgeSet.ncard + 1 ≤ B.card := by
  have h := forest_card (within H B) (hH.anti (within_le H B))
  obtain ⟨b0, hb0⟩ := hB
  have iso : ∀ v, v ∉ B → ∀ w, (within H B).Reachable v w → v = w := by
    intro v hv w ⟨p⟩
    cases p with
    | nil => rfl
    | cons e _ => exact absurd e.2.1 hv
  let f : Option {v : Fin n // v ∉ B} → (within H B).ConnectedComponent
    | none => (within H B).connectedComponentMk b0
    | some v => (within H B).connectedComponentMk v.1
  have inj : Function.Injective f := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) e
    · rfl
    · have := iso b hb b0 (ConnectedComponent.exact e).symm
      exact absurd hb0 (this ▸ hb)
    · have := iso a ha b0 (ConnectedComponent.exact e)
      exact absurd hb0 (this ▸ ha)
    · have := iso a ha b (ConnectedComponent.exact e)
      subst this
      rfl
  have := Nat.card_le_card_of_injective f inj
  rw [Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_coe, Fintype.card_fin] at this
  rw [Fintype.card_fin] at h
  have : B.card ≤ n := le_trans (Finset.card_le_univ _) (by simp)
  omega

/-- If the regions are closed under graph edges inside a forest component, then some graph edge
joins two components of the forest with both ends in regions. -/
theorem exists_good_edge {G F : SimpleGraph (Fin n)} {k : ℕ} (hG : G.Connected)
    (hT : HasSpanningTreeLE G k) (hFG : F ≤ G) (hF : F.IsAcyclic)
    (hc : 2 ≤ numComponents F) (cov : Fin n → Prop) (reg : Fin n → Fin n → Prop)
    (hbad : ∀ v, ¬ cov v → deg F v = k + 1)
    (hrefl : ∀ v, cov v → reg v v) (htrans : ∀ a b c, reg a b → reg b c → reg a c)
    (hreg : ∀ a b, reg a b → cov a → cov b → ∃ p : F.Walk a b, ∀ v ∈ p.support, cov v)
    (hclosed : ∀ a b, cov a → cov b → G.Adj a b → F.Reachable a b → reg a b) :
    ∃ x y, G.Adj x y ∧ ¬ F.Reachable x y ∧ cov x ∧ cov y := by
  by_contra hno
  have closed : ∀ a b, cov a → cov b → G.Adj a b → reg a b ∧ F.Reachable a b := by
    intro a b ha hb e
    by_cases r : F.Reachable a b
    · exact ⟨hclosed a b ha hb e r, r⟩
    · exact absurd ⟨a, b, e, r, ha, hb⟩ hno
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n), B = Finset.univ.filter fun v => ¬ cov v := ⟨_, rfl⟩
  have memB : ∀ v, v ∈ B ↔ ¬ cov v := fun v => by simp [hB]
  have hc' : 2 ≤ Nat.card F.ConnectedComponent := hc
  by_cases hBe : B = ∅
  · have all : ∀ v, cov v := fun v => by
      by_contra h
      have := (memB v).2 h
      rw [hBe] at this
      exact Finset.notMem_empty _ this
    have : F.Preconnected := by
      intro a b
      obtain ⟨p⟩ := hG.preconnected a b
      induction p with
      | nil => exact .rfl
      | cons e _ ih => exact (closed _ _ (all _) (all _) e).2.trans ih
    have : Subsingleton F.ConnectedComponent := this.subsingleton_connectedComponent
    have := Finite.card_le_one_iff_subsingleton.2 this
    omega
  have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.2 hBe
  obtain ⟨T, ⟨hTG, hTt⟩, hTd⟩ := hT
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), S = Bᶜ := ⟨_, rfl⟩
  have memS : ∀ v, v ∈ S ↔ cov v := fun v => by
    rw [hS, Finset.mem_compl, memB, not_not]
  -- components of `T - B` map onto components of `F - B`
  have step : ∀ a b, (within T S).Adj a b → (within F S).Reachable a b := by
    intro a b ⟨e, ha, hb⟩
    have ca := (memS a).1 ha
    have cb := (memS b).1 hb
    obtain ⟨p, hp⟩ := hreg a b (closed a b ca cb (hTG e)).1 ca cb
    have : ∀ {u v : Fin n} (q : F.Walk u v), (∀ z ∈ q.support, cov z) →
        (within F S).Reachable u v := by
      intro u v q
      induction q with
      | nil => exact fun _ => .rfl
      | @cons u v w e q ih =>
        intro h
        have hu := h u (by simp)
        have hv := h v (by simp)
        have : (within F S).Adj u v := ⟨e, (memS u).2 hu, (memS v).2 hv⟩
        exact this.reachable.trans (ih (fun z hz => h z (by simp [hz])))
    exact this p hp
  have mono : ∀ a b, (within T S).Reachable a b → (within F S).Reachable a b := by
    intro a b ⟨p⟩
    induction p with
    | nil => exact .rfl
    | cons e _ ih => exact (step _ _ e).trans ih
  have le : Nat.card (within F S).ConnectedComponent ≤ Nat.card (within T S).ConnectedComponent := by
    let f : (within T S).ConnectedComponent → (within F S).ConnectedComponent :=
      Quot.lift (fun v => (within F S).connectedComponentMk v)
        (fun a b h => ConnectedComponent.sound (mono a b h))
    refine Nat.card_le_card_of_surjective f (fun c => ?_)
    induction c using ConnectedComponent.ind with
    | _ v => exact ⟨(within T S).connectedComponentMk v, rfl⟩
  have cF := forest_card F hF
  have cT := forest_card T hTt.isAcyclic
  have cFS := forest_card (within F S) (hF.anti (within_le F S))
  have cTS := forest_card (within T S) (hTt.isAcyclic.anti (within_le T S))
  have oneT : Nat.card T.ConnectedComponent = 1 := by
    have : Subsingleton T.ConnectedComponent :=
      hTt.connected.preconnected.subsingleton_connectedComponent
    have : Nonempty T.ConnectedComponent := hTt.connected.nonempty.map T.connectedComponentMk
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
  have split : ∀ H : SimpleGraph (Fin n), H.edgeSet.ncard + (within H B).edgeSet.ncard
      = (within H S).edgeSet.ncard + ∑ v ∈ B, deg H v := by
    intro H
    have h := edge_split H B
    rw [within_edges, within_edges, ← coe_edgeFinset, Set.ncard_coe_finset]
    have : (H.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S)
        = H.edgeFinset.filter fun e => ∀ v ∈ e, v ∉ B := by
      refine Finset.filter_congr (fun e _ => ?_)
      simp only [hS, Finset.mem_compl]
    rw [this]
    exact h
  have sF := split F
  have sT := split T
  have bF := within_forest hF hBne
  have dF : ∑ v ∈ B, deg F v = B.card * (k + 1) := by
    rw [Finset.sum_congr rfl (fun v hv => hbad v ((memB v).1 hv)), Finset.sum_const, smul_eq_mul]
  have dT : ∑ v ∈ B, deg T v ≤ B.card * k := by
    refine le_trans (Finset.sum_le_card_nsmul B _ k (fun v _ => ?_)) (by rw [smul_eq_mul])
    exact hTd v
  rw [Nat.mul_add, Nat.mul_one] at dF
  omega

end MinDegST.F13
end

section
/-! Lemma 13.2, from the program specification `exists_merge_program`. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Classical

namespace MinDegST.F13

open MinDegST.AddOne MinDegST.RAM MinDegST.Reg MinDegST.Red SimpleGraph CongruencyTU

variable {n : ℕ}

/-! ## Changing the parent codes outside the tree -/

theorem rooted_congr {T : Finset ℕ} {r : ℕ} {pr pr' dep dep' : ℕ → ℕ} (h : IsRooted T r pr dep)
    (hp : ∀ v ∈ T, pr' v = pr v) (hd : ∀ v ∈ T, dep' v = dep v) : IsRooted T r pr' dep' := by
  refine ⟨h.root_mem, (hd r h.root_mem).trans h.dep_root, ?_, fun v hv hne => ?_⟩
  · rw [hp r h.root_mem]
    exact h.pr_root
  · obtain ⟨p, hpT, e1, e2⟩ := h.par v hv hne
    exact ⟨p, hpT, (hp v hv).trans e1, by rw [hd v hv, hd p hpT]; exact e2⟩

theorem conn_congr {S : Finset ℕ} {pr pr' : ℕ → ℕ} (h : ∀ v ∈ S, pr' v = pr v) :
    Conn pr' S ↔ Conn pr S := by
  unfold Conn
  refine exists_congr (fun t => and_congr_right (fun _ => ?_))
  refine forall_congr' (fun v => forall_congr' (fun hv => ?_))
  rw [h v hv]

theorem pathFun_congr {T : Finset ℕ} {pr pr' : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}
    (h : IsPathFun T pr path) (e : ∀ v ∈ T, pr' v = pr v) : IsPathFun T pr' path := by
  refine ⟨fun x hx y hy => ?_, h.left, h.right, h.sub, fun S hS hc x hx y hy => ?_⟩
  · exact (conn_congr (fun v hv => e v (h.sub x hx y hy hv))).2 (h.conn x hx y hy)
  · exact h.min S hS ((conn_congr (fun v hv => e v (hS hv))).1 hc) x hx y hy

theorem hist_congr {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ} {pr pr' : ℕ → ℕ}
    {T : Finset ℕ} {s : ℕ → Prop} [DecidablePred s] {X Y A : ℕ → ℕ} {Q : Finset (Finset ℕ)}
    (hP : IsPathFun T pr path) (e : ∀ v ∈ T, pr' v = pr v)
    (h : Hist adj path pr (MinDegST.Reg.init T s) X Y A Q) :
    Hist adj path pr' (MinDegST.Reg.init T s) X Y A Q := by
  induction h with
  | init => exact .init
  | step Q x y R₁ R₂ hh h1 h2 h3 h4 h5 h6 hrec ih =>
    obtain ⟨sub, _, _⟩ := hh.tree hP
    refine .step Q x y R₁ R₂ ih h1 h2 h3 h4 h5 h6 (fun v hv hn => ?_)
    obtain ⟨r1, r2, r3, r4⟩ := hrec v hv hn
    have PT := hP.sub x (sub R₁ h1 h4) y (sub R₂ h2 h5)
    refine ⟨r1, r2, r3, ?_⟩
    rw [e v (PT hv), e _ (PT r3)]
    exact r4

/-! ## Editing inside a region does not change reachability -/

theorem reach_replace {H H' : SimpleGraph (Fin n)}
    (h : ∀ u v, H.Adj u v → H'.Reachable u v) {a b : Fin n} (r : H.Reachable a b) :
    H'.Reachable a b := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => exact .rfl
  | cons e _ ih => exact (h _ _ e).trans ih

theorem reach_edit {H H' : SimpleGraph (Fin n)} {S : Finset (Fin n)} (c : FConn H S)
    (c' : FConn H' S) (e : ∀ u v, ¬ (u ∈ S ∧ v ∈ S) → (H'.Adj u v ↔ H.Adj u v))
    (a b : Fin n) : H'.Reachable a b ↔ H.Reachable a b := by
  constructor
  · refine reach_replace (fun u v h => ?_)
    by_cases d : u ∈ S ∧ v ∈ S
    · obtain ⟨p, _⟩ := c u d.1 v d.2
      exact ⟨p⟩
    · exact ((e u v d).1 h).reachable
  · refine reach_replace (fun u v h => ?_)
    by_cases d : u ∈ S ∧ v ∈ S
    · obtain ⟨p, _⟩ := c' u d.1 v d.2
      exact ⟨p⟩
    · exact ((e u v d).2 h).reachable

theorem card_comp_congr {H H' : SimpleGraph (Fin n)}
    (h : ∀ a b, H'.Reachable a b ↔ H.Reachable a b) :
    Nat.card H'.ConnectedComponent = Nat.card H.ConnectedComponent := by
  refine Nat.card_congr (Quot.congrRight (fun a b => h a b))

theorem main_thm13 :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
        (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)),
        G.Connected → IsEdgeListOf G es → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 2 ≤ numComponents F →
          WordBounded P (encForestInput n es k fs) width (n + es.length) ∧
          HaltsWithin P (encForestInput n es k fs)
            (K * (es.length : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ F' : SimpleGraph (Fin n), EncodesEdges out F' ∧
              IsForestOf G F' ∧ Feasible k F' ∧ numComponents F' + 1 = numComponents F) := by
  obtain ⟨prog13, spec⟩ := exists_merge_program
  refine ⟨RAM.program prog13, Nat.size 3000 + 1, 100000000, 1, RAM.deterministic_program _,
    by norm_num, ?_⟩
  intro n G es k F fs hG hes hST hk hF hfeas hfs hcomp
  have hn0 : 0 < n := by omega
  have hGn := vertices_le_edges hG hes
  have hfsn := forest_edges_le hF.2 hn0 hfs
  obtain ⟨toF, htoF⟩ : ∃ f : ℕ → Fin n, f = fun a => if h : a < n then ⟨a, h⟩
      else ⟨0, hn0⟩ := ⟨_, rfl⟩
  have toF_val : ∀ a < n, (toF a).val = a := fun a ha => by
    rw [htoF]; simp [ha]
  have toF_fin : ∀ v : Fin n, toF v.val = v := fun v => Fin.val_injective (toF_val _ v.isLt)
  -- the components
  obtain ⟨comp, hcompd⟩ : ∃ c : Fin n → Finset (Fin n),
      c = fun v => Finset.univ.filter fun w => F.Reachable v w := ⟨_, rfl⟩
  have memc : ∀ v w, w ∈ comp v ↔ F.Reachable v w := fun v w => by simp [hcompd]
  have cself : ∀ v, v ∈ comp v := fun v => (memc v v).2 .rfl
  have ceq : ∀ v w, F.Reachable v w → comp w = comp v := by
    intro v w r
    ext z
    rw [memc, memc]
    exact ⟨fun h => r.trans h, fun h => r.symm.trans h⟩
  have cne : ∀ v, (comp v).Nonempty := fun v => ⟨v, cself v⟩
  obtain ⟨rt, hrt⟩ : ∃ r : Fin n → Fin n, r = fun v => (comp v).min' (cne v) := ⟨_, rfl⟩
  have rt_mem : ∀ v, rt v ∈ comp v := fun v => by rw [hrt]; exact (comp v).min'_mem _
  have rt_le : ∀ v, ∀ u ∈ comp v, rt v ≤ u := fun v u hu => by
    rw [hrt]; exact (comp v).min'_le u hu
  have rt_eq : ∀ v w, F.Reachable v w → rt w = rt v := by
    intro v w r
    rw [hrt]
    simp only [ceq v w r]
  have cFc : ∀ v, FConn F (comp v) := fun v =>
    conn_reach F F le_rfl v _ (fun w => memc v w)
  have tree : ∀ v, Tree F (comp v) (rt v) 0 := fun v => ⟨hF.2, cFc v, rt_mem v, Or.inl rfl⟩
  obtain ⟨Cmp, hCmp⟩ : ∃ c : ℕ → Finset ℕ, c = fun a => valSet (comp (toF a)) := ⟨_, rfl⟩
  obtain ⟨root, hroot⟩ : ∃ r : ℕ → ℕ, r = fun a => (rt (toF a)).val := ⟨_, rfl⟩
  obtain ⟨pr, hpr⟩ : ∃ p : ℕ → ℕ, p = fun a => prF F (rt (toF a)) 0 a := ⟨_, rfl⟩
  obtain ⟨dep, hdep⟩ : ∃ p : ℕ → ℕ, p = fun a => depF F (rt (toF a)) a := ⟨_, rfl⟩
  have Cv : ∀ v : Fin n, Cmp v.val = valSet (comp v) := fun v => by rw [hCmp]; simp only [toF_fin]
  have rv : ∀ v : Fin n, root v.val = (rt v).val := fun v => by rw [hroot]; simp only [toF_fin]
  have fin : ∀ a < n, ∃ v : Fin n, v.val = a := fun a ha => ⟨⟨a, ha⟩, rfl⟩
  have prc : ∀ v : Fin n, ∀ a ∈ valSet (comp v), pr a = prF F (rt v) 0 a := by
    intro v a ha
    obtain ⟨w, hw, rfl⟩ := mem_valSet.1 ha
    rw [hpr]
    simp only [toF_fin]
    rw [rt_eq v w ((memc v w).1 hw)]
  have depc : ∀ v : Fin n, ∀ a ∈ valSet (comp v), dep a = depF F (rt v) a := by
    intro v a ha
    obtain ⟨w, hw, rfl⟩ := mem_valSet.1 ha
    rw [hdep]
    simp only [toF_fin]
    rw [rt_eq v w ((memc v w).1 hw)]
  obtain ⟨esN, hesN⟩ : ∃ l, l = valPairs es := ⟨_, rfl⟩
  obtain ⟨fsN, hfsN⟩ : ∃ l, l = valPairs fs := ⟨_, rfl⟩
  have hdeg : ∀ v : Fin n, (eadj fsN v.val).length = deg F v := fun v => by
    rw [hfsN]; exact eadj_length hfs v
  have hslk : ∀ v : Fin n, (slk k fsN v.val ↔ deg F v ≤ k) := fun v => by
    unfold slk; rw [hdeg]
  have hadj : ∀ a b : Fin n, (b.val ∈ eadj esN a.val ↔ G.Adj a b) := by
    intro a b
    rw [hesN, eadj_mem hes]
    constructor
    · rintro ⟨b', e, h⟩
      exact Fin.val_injective e ▸ h
    · exact fun h => ⟨b, rfl, h⟩
  -- the transfer of the outcome of a component
  have trans : ∀ (Q : ℕ → Finset (Finset ℕ)), (∀ a < n, Outcome (eadj esN) (pathF F)
      (MinDegST.Reg.init (Cmp a) (slk k fsN)) (Q (root a))) → ∀ v : Fin n,
      RegionOutcome G F k (comp v) ((Q (rt v).val).image (lift n)) := by
    intro Q hQ v
    have := hQ v.val v.isLt
    rw [Cv, rv] at this
    exact outcome_transfer hF.2 (cFc v) (fun a _ b _ => hadj a b) (fun a _ => hslk a) this
  have D : Data n k esN fsN Cmp root pr dep (pathF F) := by
    refine
      { es_lt := hesN ▸ valPairs_lt es
        fs_lt := hfsN ▸ valPairs_lt fs
        k_lt := hk
        n_le := by rw [hesN, valPairs_length]; exact hGn
        fs_le := by rw [hfsN, valPairs_length]; exact hfsn
        self := fun a ha => ?_
        cmp_lt := fun a ha u hu => ?_
        cmp_eq := fun a ha u hu => ?_
        tree := fun a ha => ?_
        pr_root := fun a ha => ?_
        pfun := fun a ha => ?_
        pr_le := fun a ha => ?_
        dep_le := fun a ha => ?_
        fl_nodup := fun a ha => ?_
        fl_mem := fun a ha w => ?_
        good := fun Q hQ => ?_ }
    · obtain ⟨v, rfl⟩ := fin a ha
      rw [Cv, val_mem_valSet]
      exact cself v
    · obtain ⟨v, rfl⟩ := fin a ha
      rw [Cv] at hu
      exact lt_of_mem_valSet hu
    · obtain ⟨v, rfl⟩ := fin a ha
      rw [Cv] at hu
      obtain ⟨w, hw, rfl⟩ := mem_valSet.1 hu
      have r := (memc v w).1 hw
      rw [Cv, Cv, rv, rv, ceq v w r, rt_eq v w r]
      exact ⟨rfl, rfl⟩
    · obtain ⟨v, rfl⟩ := fin a ha
      rw [Cv, rv]
      exact rooted_congr (tree v).rooted (prc v) (depc v)
    · obtain ⟨v, rfl⟩ := fin a ha
      rw [rv, prc v _ (val_mem_valSet.2 (rt_mem v)), prF_val, if_pos rfl]
    · obtain ⟨v, rfl⟩ := fin a ha
      rw [Cv]
      exact pathFun_congr (tree v).pathFun (prc v)
    · obtain ⟨v, rfl⟩ := fin a ha
      have m : v.val ∈ valSet (comp v) := val_mem_valSet.2 (cself v)
      rw [prc v _ m]
      exact (tree v).pr_le (Nat.zero_le _) m
    · obtain ⟨v, rfl⟩ := fin a ha
      have m : v.val ∈ valSet (comp v) := val_mem_valSet.2 (cself v)
      rw [depc v _ m]
      exact (tree v).dep_le m
    · rw [hfsN]
      exact eadj_nodup_of hfs a
    · obtain ⟨v, rfl⟩ := fin a ha
      have m : v.val ∈ valSet (comp v) := val_mem_valSet.2 (cself v)
      rw [Cv, prc v _ m, hfsN, eadj_mem hfs]
      have e : (∃ b : Fin n, b.val = w ∧ F.Adj v b)
          ↔ ∃ b ∈ comp v, b.val = w ∧ F.Adj v b := by
        constructor
        · rintro ⟨b, e, h⟩
          exact ⟨b, (memc v b).2 h.reachable, e, h⟩
        · rintro ⟨b, _, e, h⟩
          exact ⟨b, e, h⟩
      rw [e, (tree v).nbr (cself v) w]
      have l : (w ∈ valSet (comp v) ∧ pr w = v.val + 1) ↔
          (w ∈ valSet (comp v) ∧ prF F (rt v) 0 w = v.val + 1) :=
        and_congr_right (fun h => by rw [prc v w h])
      rw [l]
      refine or_congr Iff.rfl ⟨fun h => h.2, fun h => ⟨fun c => ?_, h⟩⟩
      rw [prF_val, if_pos c] at h
      omega
    · -- a good edge
      have O := trans Q hQ
      obtain ⟨QF, hQF⟩ : ∃ q : Fin n → Finset (Finset (Fin n)),
          q = fun v => (Q (rt v).val).image (lift n) := ⟨_, rfl⟩
      have OQ : ∀ v, RegionOutcome G F k (comp v) (QF v) := fun v => by rw [hQF]; exact O v
      have I : ∀ v, RegInv F (comp v) (QF v) := fun v => star_inv hF.2 (cFc v) (OQ v).1
      have Qeq : ∀ a b, F.Reachable a b → QF b = QF a := fun a b r => by
        rw [hQF]
        simp only [rt_eq a b r]
      have inc : ∀ v, ∀ R ∈ QF v, ∀ w ∈ R, F.Reachable v w ∧ QF w = QF v := by
        intro v R hR w hw
        have r := (memc v w).1 (((I v).ok R hR).1 hw)
        exact ⟨r, Qeq v w r⟩
      obtain ⟨cov, hcov⟩ : ∃ c : Fin n → Prop, c = fun v => ∃ R ∈ QF v, v ∈ R := ⟨_, rfl⟩
      obtain ⟨reg, hreg⟩ : ∃ r : Fin n → Fin n → Prop,
          r = fun a b => ∃ R ∈ QF a, a ∈ R ∧ b ∈ R := ⟨_, rfl⟩
      obtain ⟨x, y, hxy, hnr, hx, hy⟩ := exists_good_edge (G := G) (F := F) (k := k) hG hST hF.1 hF.2
        hcomp cov reg
        (fun v hv => by
          have h1 := hfeas v
          have h2 : ¬ deg F v ≤ k := by
            intro s
            apply hv
            have : {v} ∈ regionInit k F (comp v) := by
              unfold regionInit
              exact Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨cself v, s⟩, rfl⟩
            obtain ⟨R, hR, sub⟩ := star_mono (OQ v).1 _ this
            rw [hcov]
            exact ⟨R, hR, sub (Finset.mem_singleton_self _)⟩
          omega)
        (fun v hv => by
          rw [hcov] at hv
          obtain ⟨R, hR, h⟩ := hv
          rw [hreg]
          exact ⟨R, hR, h, h⟩)
        (fun a b c h1 h2 => by
          rw [hreg] at h1 h2 ⊢
          obtain ⟨R, hR, ha, hb⟩ := h1
          obtain ⟨S, hS, hb', hc⟩ := h2
          rw [(inc a R hR b hb).2] at hS
          have e := (I a).disj R hR S hS b hb hb'
          exact ⟨R, hR, ha, e ▸ hc⟩)
        (fun a b h _ _ => by
          rw [hreg] at h
          obtain ⟨R, hR, ha, hb⟩ := h
          obtain ⟨p, hp⟩ := ((I a).ok R hR).2.1 a ha b hb
          refine ⟨p, fun v hv => ?_⟩
          rw [hcov]
          have := inc a R hR v (hp v hv)
          exact ⟨R, this.2 ▸ hR, hp v hv⟩)
        (fun a b ha hb e r => by
          rw [hcov] at ha hb
          obtain ⟨R, hR, haR⟩ := ha
          obtain ⟨S, hS, hbS⟩ := hb
          rw [Qeq a b r] at hS
          have : R = S := by
            by_contra ne
            exact (OQ a).2 ⟨_, a, b, R, S, hR, hS, ne, haR, hbS, e, rfl⟩
          rw [hreg]
          exact ⟨R, hR, haR, this ▸ hbS⟩)
      have back : ∀ v : Fin n, cov v → ∃ R ∈ Q (root v.val), v.val ∈ R := by
        intro v hv
        rw [hcov, hQF] at hv
        obtain ⟨R, hR, hvR⟩ := hv
        obtain ⟨R0, hR0, rfl⟩ := Finset.mem_image.1 hR
        exact ⟨R0, by rw [rv]; exact hR0, mem_lift.1 hvR⟩
      have out : ∀ a b : Fin n, b.val ∉ Cmp a.val → ¬ F.Reachable a b := by
        intro a b h r
        rw [Cv, val_mem_valSet, memc] at h
        exact h r
      have nin : ∀ a b : Fin n, ¬ F.Reachable a b → b.val ∉ Cmp a.val := by
        intro a b h c
        rw [Cv, val_mem_valSet, memc] at c
        exact h c
      have : (x.val, y.val) ∈ esN ∨ (y.val, x.val) ∈ esN :=
        (mem_eadj' esN x.val y.val).1 ((hadj x y).2 hxy)
      rcases this with m | m
      · exact ⟨_, m, nin x y hnr, back x hx, back y hy⟩
      · exact ⟨_, m, nin y x (fun r => hnr r.symm), back y hy, back x hx⟩
  obtain ⟨I, hI⟩ : ∃ I, I = input13 n k esN fsN := ⟨_, rfl⟩
  have henc : encForestInput n es k fs = I.map fun a : ℕ => (a : ℤ) := by
    rw [hI]
    unfold encForestInput encGraph input13
    rw [hesN, hfsN, ← pairs_cast es, ← pairs_cast fs]
    simp [valPairs_length]
  rw [henc]
  have hIlen : I.length = 4 + 2 * es.length + 2 * fs.length := by
    have e1 : ∀ l : List (ℕ × ℕ), (pairs l).length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons e t ih =>
        simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons,
          List.length_nil] at ih ⊢
        omega
    rw [hI]
    simp only [input13, List.length_append, List.length_cons, List.length_nil, e1]
    rw [hesN, hfsN, valPairs_length, valPairs_length]
    omega
  obtain ⟨V, hVd⟩ : ∃ V, V = 3000 * (n + es.length + 2) := ⟨_, rfl⟩
  have hVbig : 200 * (n + I.length) + 2000 ≤ V := by omega
  have hIle : ∀ a ∈ I, a ≤ V := by
    intro a ha
    rw [hI] at ha
    simp only [input13, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (((rfl | rfl) | ha) | (rfl | rfl)) | ha
    · omega
    · rw [hesN, valPairs_length]; omega
    · simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨e, he, ha⟩ := ha
      have := D.es_lt e he
      rcases ha with rfl | rfl <;> omega
    · omega
    · rw [hfsN, valPairs_length]; omega
    · simp only [pairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
      obtain ⟨e, he, ha⟩ := ha
      have := D.fs_lt e he
      rcases ha with rfl | rfl <;> omega
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : RAM.Regs, σ0 = (initState (I.map fun a : ℕ => (a : ℤ))).reg :=
    ⟨_, rfl⟩
  obtain ⟨s0, sseg, szero⟩ := init_facts I σ0 hσ0
  have hb : RAM.Bounded V (initState (I.map fun a : ℕ => (a : ℤ))).reg := by
    refine RAM.bounded_init _ (by rw [List.length_map]; omega) (fun z hz => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    simpa using hIle a ha
  have run := spec V n k esN fsN Cmp root pr dep (pathF F) D I hI σ0 s0 sseg szero (hσ0 ▸ hb)
    hVbig
  refine RAM.haltsWithin_of_runs (V := V) (C := 3000) hb (by omega) ?_
  rw [← hσ0]
  refine RAM.r_mono run ?_
  rintro t σ' ⟨ht, X, Y, A, Q, hQ, e, hemem, hecmp, ⟨R1, hR1, h1⟩, ⟨R2, hR2, h2⟩, hZ⟩
  refine ⟨?_, ?_⟩
  · rw [pow_one]
    have hlog := one_le_logb n
    have hsz := size_le_logb n
    obtain ⟨Lg, hX⟩ : ∃ X, X = Real.logb 2 ((n : ℝ) + 2) := ⟨_, rfl⟩
    rw [← hX] at hlog hsz ⊢
    rw [hesN, hfsN, valPairs_length, valPairs_length] at ht
    have htN : t ≤ 1000000 * (Nat.size n + 2) * (5 * es.length + 3) :=
      le_trans ht (Nat.mul_le_mul_left _ (by omega))
    have htR : (t : ℝ) ≤ 1000000 * ((Nat.size n : ℝ) + 2) * (5 * (es.length : ℝ) + 3) := by
      exact_mod_cast htN
    have hm : (1 : ℝ) ≤ es.length := by
      have : 2 ≤ n := by
        have : numComponents F ≤ n := by
          unfold numComponents
          refine le_trans (Nat.card_le_card_of_surjective F.connectedComponentMk
            (fun c => c.exists_rep)) (by simp)
        omega
      exact_mod_cast (show 1 ≤ es.length by omega)
    have h1' : (t : ℝ) ≤ 1000000 * (4 * Lg) * (8 * (es.length : ℝ)) := by
      refine le_trans htR (mul_le_mul (mul_le_mul_of_nonneg_left hsz (by norm_num)) (by linarith)
        (by positivity) (by positivity))
    have h3 : (0 : ℝ) ≤ (es.length : ℝ) * Lg := mul_nonneg (by positivity) (by linarith)
    nlinarith
  · -- the output
    obtain ⟨x, y, hxe, hye, hGxy⟩ : ∃ x y : Fin n, x.val = e.1 ∧ y.val = e.2 ∧ G.Adj x y := by
      have := D.es_lt e hemem
      obtain ⟨x, hx⟩ := fin e.1 this.1
      obtain ⟨y, hy⟩ := fin e.2 this.2
      refine ⟨x, y, hx, hy, (hadj x y).1 ?_⟩
      rw [hx, hy]
      exact (mem_eadj' esN _ _).2 (Or.inl hemem)
    rw [← hxe] at hR1 h1
    rw [← hye] at hR2 h2
    have hnr : ¬ F.Reachable x y := by
      intro r
      apply hecmp
      rw [← hxe, ← hye, Cv, val_mem_valSet, memc]
      exact r
    -- the data of one end
    have side : ∀ (v : Fin n) (R : Finset ℕ), R ∈ Q (root v.val) → v.val ∈ R →
        ∃ Z, RTree (slk k fsN) X Y v.val Z ∧ Z.Nodup ∧ MinDegST.Red.Inside (slk k fsN) X Y A R Z ∧
          FConn F (lift n R) ∧ (∀ a : Fin n, a.val ∈ R → F.Reachable v a) ∧
          AddOK (slk k fsN) X Y G F Z ∧ Good (slk k fsN) X Y A G F k R v.val Z := by
      intro v R hR hvR
      have h := (hQ v.val v.isLt).1
      have pf : IsPathFun (valSet (comp v)) pr (pathF F) :=
        pathFun_congr (tree v).pathFun (prc v)
      rw [Cv] at h
      have h' : Hist (eadj esN) (pathF F) (prF F (rt v) 0)
          (MinDegST.Reg.init (valSet (comp v)) (slk k fsN)) X Y A (Q (root v.val)) :=
        hist_congr pf (fun a ha => (prc v a ha).symm) h
      obtain ⟨sub, _, tr⟩ := h.tree pf
      obtain ⟨Z, hZt, hZnd, hZin⟩ := tr R hR v.val hvR
      have H := history (G := G) (k := k) (slk := slk k fsN) hF.1 hfeas (tree v)
        (fun a _ b _ => hadj a b) (fun a _ => hslk a) h' R hR
      obtain ⟨ok, good⟩ := H.2 v.val hvR Z hZt
      refine ⟨Z, hZt, hZnd, hZin, H.1, fun a ha => ?_, ok, good⟩
      have := sub R hR ha
      rw [val_mem_valSet, memc] at this
      exact this
    obtain ⟨Z1, t1, nd1, in1, c1, r1, ok1, good1⟩ := side x R1 hR1 h1
    obtain ⟨Z2, t2, nd2, in2, c2, r2, ok2, good2⟩ := side y R2 hR2 h2
    have d12 : ∀ a : Fin n, a.val ∈ R1 → a.val ∉ R2 := fun a a1 a2 =>
      hnr ((r1 a a1).trans (r2 a a2).symm)
    have d12' : ∀ z, z ∈ R1 → z ∉ R2 := by
      intro z z1 z2
      have hz : z < n := by
        have h := (hQ x.val x.isLt).1
        rw [Cv] at h
        have pf : IsPathFun (valSet (comp x)) pr (pathF F) :=
          pathFun_congr (tree x).pathFun (prc x)
        exact lt_of_mem_valSet ((h.tree pf).1 R1 hR1 z1)
      obtain ⟨a, rfl⟩ := fin z hz
      exact d12 a z1 z2
    have xR : x.val ∈ R1 := h1
    have yR : y.val ∈ R2 := h2
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := good1 F hF.1 hF.2 (fun _ _ _ _ => Iff.rfl)
      (fun _ _ => rfl) hfeas
    obtain ⟨H1, eH1⟩ : ∃ H1, H1 = edit (slk k fsN) X Y A F Z1 := ⟨_, rfl⟩
    rw [← eH1] at a1 a2 a3 a4 a5 a6
    have ag1 : ∀ a b : Fin n, ¬ (a.val ∈ R1 ∧ b.val ∈ R1) → (H1.Adj a b ↔ F.Adj a b) :=
      fun a b c => eH1 ▸ in1.adj_iff c
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := good2 H1 a1 a2
      (fun a b ha hb => ag1 a b (fun c => d12 a c.1 ha))
      (fun a ha => a6 a (fun c => d12 a c ha)) a5
    obtain ⟨H2, eH2⟩ : ∃ H2, H2 = edit (slk k fsN) X Y A H1 Z2 := ⟨_, rfl⟩
    rw [← eH2] at b1 b2 b3 b4 b5 b6
    have ag2 : ∀ a b : Fin n, ¬ (a.val ∈ R2 ∧ b.val ∈ R2) → (H2.Adj a b ↔ H1.Adj a b) :=
      fun a b c => eH2 ▸ in2.adj_iff c
    have reach1 : ∀ a b, H1.Reachable a b ↔ F.Reachable a b :=
      reach_edit c1 a3 (fun u v c => ag1 u v (fun d => c ⟨mem_lift.2 d.1, mem_lift.2 d.2⟩))
    have c2' : FConn H1 (lift n R2) := by
      refine fconn_replace c2 (fun u hu v hv h => ?_)
      exact .adj ((ag1 u v (fun c => d12 u c.1 (mem_lift.1 hu))).2 h) hu hv
    have reach2 : ∀ a b, H2.Reachable a b ↔ F.Reachable a b := fun a b =>
      (reach_edit c2' b3 (fun u v c => ag2 u v (fun d => c ⟨mem_lift.2 d.1, mem_lift.2 d.2⟩))
        a b).trans (reach1 a b)
    have hnr2 : ¬ H2.Reachable x y := fun c => hnr ((reach2 x y).1 c)
    have hxy' : x ≠ y := hGxy.ne
    have hJ : ¬ H2.Adj x y := fun c => hnr2 c.reachable
    obtain ⟨F', hF'⟩ : ∃ F', F' = H2 ⊔ edge x y := ⟨_, rfl⟩
    have dx : deg H2 x ≤ k := by
      rw [b6 x (fun c => d12 x xR c)]
      exact a4 x rfl
    have dy : deg H2 y ≤ k := b4 y rfl
    obtain ⟨D1, D2, p1, p2, hfin⟩ := hZ Z1 Z2 (hxe ▸ t1) (hye ▸ t2) nd1 nd2
    obtain ⟨o0, oseg⟩ := hfin _ rfl
    rw [out_facts o0 oseg]
    refine ⟨F', ?_, ⟨?_, ?_⟩, ?_, ?_⟩
    rotate_left
    · rw [hF']
      refine sup_le b1 (fun u v h => ?_)
      rw [edge_adj] at h
      rcases h.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact hGxy
      · rw [e1, e2]; exact hGxy.symm
    · rw [hF']
      exact IsAcyclic.sup_edge_of_not_reachable hnr2 b2
    · intro v
      rw [hF', deg_add hJ hxy']
      have := b5 v
      by_cases c : v = x ∨ v = y
      · have : deg H2 v ≤ k := by
          rcases c with e | e <;> rw [e]
          exacts [dx, dy]
        rw [if_pos c]
        omega
      · rw [if_neg c]
        omega
    · unfold numComponents
      rw [hF', card_comp_sup_edge hnr2]
      exact card_comp_congr reach2
    · -- the listed edges
      obtain ⟨s, hs⟩ : ∃ s : ℕ → Prop, s = slk k fsN := ⟨_, rfl⟩
      have lt : ∀ (R : Finset ℕ) (Z : List ℕ), MinDegST.Red.Inside (slk k fsN) X Y A R Z →
          (∀ z ∈ R, z < n) → ∀ z ∈ Z, ¬ slk k fsN z → X z < n ∧ Y z < n := by
        intro R Z hin hR z hz hs
        have := (hin z hz).2 hs
        exact ⟨hR _ this.1, hR _ this.2.1⟩
      have Rlt : ∀ (v : Fin n) (R : Finset ℕ), R ∈ Q (root v.val) → ∀ z ∈ R, z < n := by
        intro v R hR z hz
        have h := (hQ v.val v.isLt).1
        rw [Cv] at h
        have pf : IsPathFun (valSet (comp v)) pr (pathF F) :=
          pathFun_congr (tree v).pathFun (prc v)
        exact lt_of_mem_valSet ((h.tree pf).1 R hR hz)
      have lt1 := lt R1 Z1 in1 (Rlt x R1 hR1)
      have lt2 := lt R2 Z2 in2 (Rlt y R2 hR2)
      obtain ⟨mk, hmk⟩ : ∃ f : List ℕ → List (Fin n × Fin n), f = fun D =>
          (D.filter fun z => ¬ slk k fsN z).map fun z => (toF (X z), toF (Y z)) := ⟨_, rfl⟩
      obtain ⟨keptF, hkeptF⟩ : ∃ l : List (Fin n × Fin n), l = fs.filter fun p =>
          ¬ (Del (slk k fsN) A Z1 p.1.val p.2.val ∨ Del (slk k fsN) A Z2 p.1.val p.2.val) :=
        ⟨_, rfl⟩
      -- facts about one block of added edges
      have block : ∀ (R : Finset ℕ) (Z D : List ℕ), D.Perm Z →
          MinDegST.Red.Inside (slk k fsN) X Y A R Z →
          (∀ z ∈ Z, ¬ slk k fsN z → X z < n ∧ Y z < n) → AddOK (slk k fsN) X Y G F Z →
          valPairs (mk D) = adds (slk k fsN) X Y D ∧
          (∀ p ∈ mk D, Add (slk k fsN) X Y Z p.1.val p.2.val ∧ G.Adj p.1 p.2 ∧
            ¬ F.Adj p.1 p.2 ∧ p.1.val ∈ R ∧ p.2.val ∈ R) ∧
          ((mk D).map fun p => s(p.1, p.2)).Nodup ∧
          (∀ a b : Fin n, Add (slk k fsN) X Y Z a.val b.val →
            s(a, b) ∈ (mk D).map fun p => s(p.1, p.2)) := by
        intro R Z D pD hin hlt ok
        have memD : ∀ z, z ∈ (D.filter fun z => ¬ slk k fsN z) ↔ z ∈ Z ∧ ¬ slk k fsN z := by
          intro z
          rw [List.mem_filter, pD.mem_iff, decide_eq_true_eq]
        have vals : ∀ z ∈ (D.filter fun z => ¬ slk k fsN z),
            (toF (X z)).val = X z ∧ (toF (Y z)).val = Y z := by
          intro z hz
          obtain ⟨hz, hs⟩ := (memD z).1 hz
          obtain ⟨a, b⟩ := hlt z hz hs
          exact ⟨toF_val _ a, toF_val _ b⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · unfold valPairs adds
          rw [hmk]
          simp only [List.map_map]
          refine List.map_congr_left (fun z hz => ?_)
          obtain ⟨a, b⟩ := vals z hz
          simp [a, b]
        · intro p hp
          rw [hmk] at hp
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
          obtain ⟨a, b⟩ := vals z hz
          obtain ⟨hz, hs⟩ := (memD z).1 hz
          have m := (hin z hz).2 hs
          have := ok.1 z hz hs _ _ a b
          refine ⟨⟨z, hz, hs, Or.inl ⟨a, b⟩⟩, this.1, this.2, ?_, ?_⟩
          · show (toF (X z)).val ∈ R
            rw [a]; exact m.1
          · show (toF (Y z)).val ∈ R
            rw [b]; exact m.2.1
        · have e : ((mk D).map fun p => s(p.1, p.2)).map (Sym2.map Fin.val)
              = (D.filter fun z => ¬ slk k fsN z).map fun z => s(X z, Y z) := by
            rw [hmk]
            simp only [List.map_map]
            refine List.map_congr_left (fun z hz => ?_)
            obtain ⟨a, b⟩ := vals z hz
            simp [a, b]
          refine List.Nodup.of_map (Sym2.map Fin.val) ?_
          rw [e]
          exact ((pD.filter _).map _).nodup_iff.2 ok.2
        · intro a b ⟨z, hz, hs, h⟩
          have hz' := (memD z).2 ⟨hz, hs⟩
          obtain ⟨va, vb⟩ := vals z hz'
          refine List.mem_map.2 ⟨(toF (X z), toF (Y z)), ?_, ?_⟩
          · rw [hmk]
            exact List.mem_map.2 ⟨z, hz', rfl⟩
          · rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · have ea : toF (X z) = a := Fin.val_injective (va.trans e1.symm)
              have eb : toF (Y z) = b := Fin.val_injective (vb.trans e2.symm)
              rw [ea, eb]
            · have ea : toF (X z) = b := Fin.val_injective (va.trans e1.symm)
              have eb : toF (Y z) = a := Fin.val_injective (vb.trans e2.symm)
              show s(toF (X z), toF (Y z)) = s(a, b)
              rw [ea, eb]
              exact Sym2.eq_swap
      obtain ⟨v1, m1, nn1, ex1⟩ := block R1 Z1 D1 p1 in1 lt1 ok1
      obtain ⟨v2, m2, nn2, ex2⟩ := block R2 Z2 D2 p2 in2 lt2 ok2
      have edel : ∀ a b : ℕ, Deleted (mark (slk k fsN) A (D1 ++ D2)) (a, b) ↔
          Del (slk k fsN) A Z1 a b ∨ Del (slk k fsN) A Z2 a b := by
        intro a b
        have mm : ∀ z, z ∈ D1 ++ D2 ↔ z ∈ Z1 ∨ z ∈ Z2 := fun z => by
          rw [List.mem_append, p1.mem_iff, p2.mem_iff]
        have both : (Del (slk k fsN) A Z1 a b ∨ Del (slk k fsN) A Z2 a b) ↔
            ∃ z, (z ∈ Z1 ∨ z ∈ Z2) ∧ ¬ slk k fsN z ∧ ((a = z ∧ b = A z) ∨ (b = z ∧ a = A z)) := by
          unfold Del
          simp only [or_and_right, exists_or]
        rw [both]
        unfold Deleted mark
        constructor
        · rintro (h | h)
          · split at h
            · rename_i c
              exact ⟨a, (mm a).1 c.1, c.2, Or.inl ⟨rfl, by simp only at h; omega⟩⟩
            · simp at h
          · split at h
            · rename_i c
              exact ⟨b, (mm b).1 c.1, c.2, Or.inr ⟨rfl, by simp only at h; omega⟩⟩
            · simp at h
        · rintro ⟨z, hz, hs, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
          · left
            subst e1
            rw [if_pos ⟨(mm _).2 hz, hs⟩, e2]
          · right
            subst e1
            rw [if_pos ⟨(mm _).2 hz, hs⟩, e2]
      have key : ∀ dl : ℕ → ℕ, (∀ a b : ℕ, Deleted dl (a, b) ↔
          Del (slk k fsN) A Z1 a b ∨ Del (slk k fsN) A Z2 a b) →
          valPairs keptF = kept dl (valPairs fs) := by
        intro dl hdl
        unfold valPairs kept
        rw [hkeptF, List.filter_map]
        congr 1
        refine List.filter_congr (fun p _ => ?_)
        simp only [Function.comp_apply]
        exact decide_eq_decide.2 (not_congr (hdl _ _).symm)
      have ekept : valPairs keptF = kept (mark (slk k fsN) A (D1 ++ D2)) fsN :=
        (key _ edel).trans (congrArg _ hfsN.symm)
      have keptmem : ∀ p ∈ keptF, p ∈ fs ∧ ¬ Del (slk k fsN) A Z1 p.1.val p.2.val ∧
          ¬ Del (slk k fsN) A Z2 p.1.val p.2.val := by
        intro p hp
        rw [hkeptF, List.mem_filter, decide_eq_true_eq, not_or] at hp
        exact ⟨hp.1, hp.2⟩
      have adj' : ∀ a b : Fin n, F'.Adj a b ↔ a ≠ b ∧
          (Add (slk k fsN) X Y Z1 a.val b.val ∨ Add (slk k fsN) X Y Z2 a.val b.val ∨
           (F.Adj a b ∧ ¬ Del (slk k fsN) A Z1 a.val b.val ∧
              ¬ Del (slk k fsN) A Z2 a.val b.val) ∨ s(a, b) = s(x, y)) := by
        intro a b
        have x1 : Add (slk k fsN) X Y Z1 a.val b.val → ¬ Del (slk k fsN) A Z2 a.val b.val :=
          fun p q => d12' _ (in1.add p).1 (in2.del q).1
        have last : (edge x y).Adj a b ↔ s(a, b) = s(x, y) ∧ a ≠ b := by
          rw [edge_adj, Sym2.eq_iff]
        rw [hF', sup_adj, eH2, edit_adj, eH1, edit_adj, last]
        constructor
        · rintro (⟨ne, ⟨⟨_, h | h⟩, nd2'⟩ | h⟩ | ⟨h, ne⟩)
          · exact ⟨ne, Or.inr (Or.inr (Or.inl ⟨h.1, h.2, nd2'⟩))⟩
          · exact ⟨ne, Or.inl h⟩
          · exact ⟨ne, Or.inr (Or.inl h)⟩
          · exact ⟨ne, Or.inr (Or.inr (Or.inr h))⟩
        · rintro ⟨ne, h | h | h | h⟩
          · exact Or.inl ⟨ne, Or.inl ⟨⟨ne, Or.inr h⟩, x1 h⟩⟩
          · exact Or.inl ⟨ne, Or.inr h⟩
          · exact Or.inl ⟨ne, Or.inl ⟨⟨ne, Or.inl ⟨h.1, h.2.1⟩⟩, h.2.2⟩⟩
          · exact Or.inr ⟨h, ne⟩
      have hxyF : ¬ F.Adj x y := fun c => hnr c.reachable
      -- an edge of `F` or added inside a region does not join the two regions
      have cross : ∀ a b : Fin n, s(a, b) = s(x, y) → ¬ (a.val ∈ R1 ∧ b.val ∈ R1) ∧
          ¬ (a.val ∈ R2 ∧ b.val ∈ R2) ∧ ¬ F.Adj a b := by
        intro a b h
        rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
          exact ⟨fun c => d12 y c.2 yR, fun c => d12 x xR c.1, hxyF⟩
        · rw [e1, e2]
          exact ⟨fun c => d12 y c.1 yR, fun c => d12 x xR c.2, fun c => hxyF c.symm⟩
      refine ⟨mk D1 ++ mk D2 ++ keptF ++ [(x, y)], ⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rw [adj']
        rcases hp with ((hp | hp) | hp) | hp
        · obtain ⟨q1, q2, _⟩ := m1 p hp
          exact ⟨q2.ne, Or.inl q1⟩
        · obtain ⟨q1, q2, _⟩ := m2 p hp
          exact ⟨q2.ne, Or.inr (Or.inl q1)⟩
        · obtain ⟨q1, q2, q3⟩ := keptmem p hp
          have := hfs.1 p q1
          exact ⟨this.ne, Or.inr (Or.inr (Or.inl ⟨this, q2, q3⟩))⟩
        · rw [hp]
          exact ⟨hxy', Or.inr (Or.inr (Or.inr rfl))⟩
      · have inl1 : ∀ e' ∈ (mk D1).map (fun p => s(p.1, p.2)),
            ∃ a b : Fin n, e' = s(a, b) ∧ a.val ∈ R1 ∧ b.val ∈ R1 ∧ ¬ F.Adj a b := by
          intro e' h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          obtain ⟨_, _, q3, q4, q5⟩ := m1 p hp
          exact ⟨_, _, rfl, q4, q5, q3⟩
        have inl2 : ∀ e' ∈ (mk D2).map (fun p => s(p.1, p.2)),
            ∃ a b : Fin n, e' = s(a, b) ∧ a.val ∈ R2 ∧ b.val ∈ R2 ∧ ¬ F.Adj a b := by
          intro e' h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          obtain ⟨_, _, q3, q4, q5⟩ := m2 p hp
          exact ⟨_, _, rfl, q4, q5, q3⟩
        have inlk : ∀ e' ∈ keptF.map (fun p => s(p.1, p.2)),
            ∃ a b : Fin n, e' = s(a, b) ∧ F.Adj a b := by
          intro e' h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact ⟨_, _, rfl, hfs.1 p (keptmem p hp).1⟩
        have Fsym : ∀ a b c d : Fin n, s(a, b) = s(c, d) → F.Adj a b → F.Adj c d := by
          intro a b c d h hh
          rw [← mem_edgeSet, ← h, mem_edgeSet]
          exact hh
        rw [List.map_append, List.map_append, List.map_append, List.nodup_append,
          List.nodup_append, List.nodup_append]
        refine ⟨⟨⟨nn1, nn2, ?_⟩, ?_, ?_⟩, by simp, ?_⟩
        · intro u hu v hv huv
          obtain ⟨a, b, e1, ha, hb, _⟩ := inl1 u hu
          obtain ⟨c, d, e2, hc, hd, _⟩ := inl2 v hv
          rw [e1, e2] at huv
          rcases Sym2.eq_iff.1 huv with ⟨q, _⟩ | ⟨q, _⟩
          · exact d12 a ha (q ▸ hc)
          · exact d12 a ha (q ▸ hd)
        · rw [hkeptF]
          exact hfs.2.1.sublist (List.filter_sublist.map _)
        · intro u hu v hv huv
          obtain ⟨c, d, e2, hh⟩ := inlk v hv
          rw [e2] at huv
          rcases List.mem_append.1 hu with hu | hu
          · obtain ⟨a, b, e1, _, _, nF⟩ := inl1 u hu
            rw [e1] at huv
            exact nF (Fsym c d a b huv.symm hh)
          · obtain ⟨a, b, e1, _, _, nF⟩ := inl2 u hu
            rw [e1] at huv
            exact nF (Fsym c d a b huv.symm hh)
        · intro u hu v hv huv
          rw [List.map_singleton, List.mem_singleton] at hv
          rw [hv] at huv
          rcases List.mem_append.1 hu with hu | hu
          rcases List.mem_append.1 hu with hu | hu
          · obtain ⟨a, b, e1, ha, hb, _⟩ := inl1 u hu
            rw [e1] at huv
            exact (cross a b huv).1 ⟨ha, hb⟩
          · obtain ⟨a, b, e1, ha, hb, _⟩ := inl2 u hu
            rw [e1] at huv
            exact (cross a b huv).2.1 ⟨ha, hb⟩
          · obtain ⟨a, b, e1, hh⟩ := inlk u hu
            rw [e1] at huv
            exact (cross a b huv).2.2 hh
      · intro e' he'
        induction e' using Sym2.ind with
        | _ a b =>
          rw [mem_edgeSet, adj'] at he'
          obtain ⟨ne, h⟩ := he'
          simp only [List.map_append, List.mem_append]
          rcases h with h | h | ⟨h, nd1', nd2'⟩ | h
          · exact Or.inl (Or.inl (Or.inl (ex1 a b h)))
          · exact Or.inl (Or.inl (Or.inr (ex2 a b h)))
          · left; right
            have : s(a, b) ∈ fs.map fun p => s(p.1, p.2) := hfs.2.2 _ h
            obtain ⟨p, hp, e⟩ := List.mem_map.1 this
            refine List.mem_map.2 ⟨p, ?_, e⟩
            rw [hkeptF, List.mem_filter, decide_eq_true_eq]
            refine ⟨hp, ?_⟩
            rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · rw [e1, e2, not_or]
              exact ⟨nd1', nd2'⟩
            · rw [e1, e2, not_or]
              exact ⟨fun c => nd1' c.symm, fun c => nd2' c.symm⟩
          · right
            simpa using Or.inl (Sym2.eq_iff.1 h) |>.resolve_right (fun c => c) |> Sym2.eq_iff.2
      · have c : ∀ l : List (Fin n × Fin n), encPairs l = (pairs (valPairs l)).map
            (fun a : ℕ => (a : ℤ)) := fun l => (pairs_cast l).symm
        have exy : valPairs [(x, y)] = [e] := by
          unfold valPairs
          rw [List.map_singleton, hxe, hye]
        have app : ∀ l1 l2 : List (ℕ × ℕ), pairs (l1 ++ l2) = pairs l1 ++ pairs l2 := by
          intro l1 l2
          unfold pairs
          rw [List.flatMap_append]
        have app' : ∀ l1 l2 : List (Fin n × Fin n), valPairs (l1 ++ l2)
            = valPairs l1 ++ valPairs l2 := by
          intro l1 l2
          unfold valPairs
          rw [List.map_append]
        rw [c, app', app', app', v1, v2, ekept, exy]

end MinDegST.F13
end

section
namespace MinDegST.AddOne

theorem chk_solution :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ) (c : ℕ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
        (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)),
        G.Connected → IsEdgeListOf G es → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 2 ≤ numComponents F →
          WordBounded P (encForestInput n es k fs) width (n + es.length) ∧
          HaltsWithin P (encForestInput n es k fs)
            (K * (es.length : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ c + K)
            (fun out => ∃ F' : SimpleGraph (Fin n), EncodesEdges out F' ∧
              IsForestOf G F' ∧ Feasible k F' ∧ numComponents F' + 1 = numComponents F) := MinDegST.F13.main_thm13

end MinDegST.AddOne

end

theorem solution : type_of% @MinDegST.AddOne.chk_solution := @MinDegST.AddOne.chk_solution
