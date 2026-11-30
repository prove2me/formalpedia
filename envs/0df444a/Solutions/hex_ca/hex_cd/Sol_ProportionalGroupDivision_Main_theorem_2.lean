-- Prove2me | solution 1 for ProportionalGroupDivision.Main.theorem_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:40:23.471743+00:00
-- url     : https://prove2.me/submissions/2fec80b0-924c-4385-ab47-16eae1ce6dd4

import Mathlib
import Definitions.hex_1e.hex_40.Def_ProportionalGroupDivision_Main_Machine

open scoped BigOperators ENNReal

namespace PGDDisproof

open ProportionalGroupDivision.Main


/-- Every pointer-register index named by the instruction is `< Q`. -/
def instrPtrOK (Q : ℕ) : PolySampIso.Instr → Prop
  | .core (.load _ q) => q < Q
  | .core (.store q _) => q < Q
  | .core (.pset q _) => q < Q
  | .core (.pcopy q q') => q < Q ∧ q' < Q
  | .core (.pinc q) => q < Q
  | .core (.pdec q) => q < Q
  | .core (.pjle q q' _) => q < Q ∧ q' < Q
  | .pointerReal _ q => q < Q
  | _ => True

/-- Two states agree except possibly on pointer registers `≥ Q`. -/
def AgreeBelow (Q : ℕ) (s s' : PolySampIso.State) : Prop :=
  s.core.pc = s'.core.pc ∧ s.core.regs = s'.core.regs ∧ s.core.mem = s'.core.mem ∧
  (∀ q, q < Q → s.core.ptrs q = s'.core.ptrs q) ∧ s.gaussCursor = s'.gaussCursor ∧
  s.expoCursor = s'.expoCursor ∧ s.halted = s'.halted ∧ s.work = s'.work


/-- Start row of group `i`: the total size of the groups before it. -/
def startRow {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ i' ∈ Finset.univ.filter (fun i' : Fin k => i' < i), n i'

/-- The valuation table whose agent `(i, j)` is the row `startRow n i + j` of `ROW`. -/
noncomputable def rowsVal {k : ℕ} (n : Fin k → ℕ) {m : ℕ} (ROW : ℕ → Fin m → ℝ) :
    Valuation n m :=
  fun i j g => ROW (startRow n i + j) g


/-- Number of "middle" shifting groups etc.: `B = 3A + K'`. -/
def Bp (K' A : ℕ) : ℕ := 3 * A + K'
/-- Number of groups. -/
def kk (K' A : ℕ) : ℕ := K' + Bp K' A
/-- Copies of each base good. -/
def tt (K' A : ℕ) : ℕ := kk K' A / 2
/-- Number of goods. -/
def mm (K' A R0 : ℕ) : ℕ := R0 * tt K' A

/-- Instance `a`: `K' + a` groups of size 8, then `B - 2a` of size 6, then `a` of size 4. -/
def sizes (K' A a : ℕ) : Fin (kk K' A) → ℕ := fun i =>
  if (i : ℕ) < K' + a then 8 else if (i : ℕ) < K' + Bp K' A - a then 6 else 4

/-- Row `r` (pair `r / 2`): good `x` has base `x % R0`; even rows are `v`, odd rows `1 - v`. -/
noncomputable def ROW (R0 : ℕ) (v : ℕ → Fin R0 → ℝ) {m : ℕ} (r : ℕ) (x : Fin m) : ℝ :=
  if h : 0 < R0 then
    (if r % 2 = 0 then v (r / 2) ⟨(x : ℕ) % R0, Nat.mod_lt _ h⟩
      else 1 - v (r / 2) ⟨(x : ℕ) % R0, Nat.mod_lt _ h⟩)
  else 0

/-- The robustness property of the design `v` (D3 produces it, D4 consumes it): for every middle
group `h ∈ [A, B − A)`, its region of `A + 3` pairs `4K' + 3h + j`, and every count vector `c` with
`c_i ≤ t` and `∑ c_i ≤ R0 t/k + 8cs`, at most half of the region's pairs are `9cs`-balanced. -/
def Robust (K' A R0 cs : ℕ) (v : ℕ → Fin R0 → ℝ) : Prop :=
  ∀ h : ℕ, A ≤ h → h < Bp K' A - A → ∀ c : Fin R0 → ℕ, (∀ i, c i ≤ tt K' A) →
    (∑ i, (c i : ℝ)) ≤ (R0 : ℝ) * tt K' A / kk K' A + 8 * cs →
    ((Finset.range (A + 3)).filter (fun j =>
      |∑ i, v (4 * K' + 3 * h + j) i * ((tt K' A : ℝ) / kk K' A - c i)| ≤ 9 * cs)).card * 2
        ≤ A + 3

/-- Parameter choice for the design size. -/
def R0of (cs : ℕ) : ℕ := 2 * (64 * (54 * cs + 2)) ^ 2

end PGDDisproof

open scoped BigOperators ENNReal
namespace PGDDisproof
open ProportionalGroupDivision.Main

theorem dis12_step (P : PolySampIso.Program) (Q : ℕ) (hP : ∀ op ∈ P, instrPtrOK Q op)
    (s s' : PolySampIso.State) (h : AgreeBelow Q s s') (ω : PolySampIso.Streams) :
    AgreeBelow Q (PolySampIso.step P ω s) (PolySampIso.step P ω s') := by
  obtain ⟨⟨pc, regs, ptrs, mem⟩, g, e, hl, w⟩ := s
  obtain ⟨⟨pc', regs', ptrs', mem'⟩, g', e', hl', w'⟩ := s'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h5 h6 h7 h8
  have hupd : ∀ (q : ℕ) (c c' : ℤ), c = c' → ∀ q'' < Q,
      Function.update ptrs q c q'' = Function.update ptrs' q c' q'' := by
    intro q c c' hc q'' hq; subst hc; by_cases hh : q'' = q
    · subst hh; simp
    · simp [Function.update_of_ne hh, h4 q'' hq]
  unfold PolySampIso.step
  cases hl
  · simp only [Bool.false_eq_true, if_false]
    cases hop : P[pc]? with
    | none => exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
    | some op =>
      have hmem : op ∈ P := List.mem_of_getElem? hop
      have hok := hP op hmem
      cases op with
      | core i =>
        have hc : (PolySampIso.coreProgram P)[pc]? = some i := by
          simp [PolySampIso.coreProgram, hop]
        simp only [SmaleNinth.RAMStep, hc]
        cases i <;> dsimp only <;> simp only [instrPtrOK] at hok
        all_goals first
          | exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
          | exact ⟨rfl, by rw [h4 _ hok], rfl, h4, rfl, rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, by rw [h4 _ hok], h4, rfl, rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, hupd _ _ _ rfl, rfl, rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, hupd _ _ _ (h4 _ hok.2), rfl, rfl, rfl, rfl⟩
          | exact ⟨rfl, rfl, rfl, hupd _ _ _ (by rw [h4 _ hok]), rfl, rfl, rfl, rfl⟩
          | (rw [h4 _ hok.1, h4 _ hok.2]; split_ifs <;> exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩)
          | (split_ifs <;> exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩)
      | pointerReal d q =>
        simp only [instrPtrOK] at hok
        exact ⟨rfl, by simp [h4 q hok], rfl, h4, rfl, rfl, rfl, rfl⟩
      | sqrt => exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
      | exp => exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
      | log => exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
      | gauss => exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
      | expo => exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
      | halt => exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩
  · simp only [if_true]
    exact ⟨rfl, rfl, rfl, h4, rfl, rfl, rfl, rfl⟩


theorem run_agree (P : PolySampIso.Program) (Q : ℕ) (hP : ∀ op ∈ P, instrPtrOK Q op)
    (s s' : PolySampIso.State) (h : AgreeBelow Q s s') (ω : PolySampIso.Streams) (t : ℕ) :
    AgreeBelow Q (PolySampIso.run P s ω t) (PolySampIso.run P s' ω t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    unfold PolySampIso.run at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact dis12_step P Q hP _ _ ih ω

def dis12_bnd : PolySampIso.Instr → ℕ
  | .core (.load _ q) => q + 1
  | .core (.store q _) => q + 1
  | .core (.pset q _) => q + 1
  | .core (.pcopy q q') => q + q' + 1
  | .core (.pinc q) => q + 1
  | .core (.pdec q) => q + 1
  | .core (.pjle q q' _) => q + q' + 1
  | .pointerReal _ q => q + 1
  | _ => 0

theorem dis12_bnd_ok (op : PolySampIso.Instr) (Q : ℕ) (h : dis12_bnd op ≤ Q) :
    instrPtrOK Q op := by
  rcases op with i | ⟨d, q⟩ | _ | _ | _ | _ | _ | _
  · cases i <;> simp only [dis12_bnd, instrPtrOK] at h ⊢ <;> omega
  · simp only [dis12_bnd, instrPtrOK] at h ⊢; omega
  all_goals simp [instrPtrOK]

theorem exists_ptr_bound (P : PolySampIso.Program) : ∃ Q : ℕ, ∀ op ∈ P, instrPtrOK Q op := by
  refine ⟨(P.map dis12_bnd).sum, fun op hop => dis12_bnd_ok op _ ?_⟩
  exact List.le_sum_of_mem (List.mem_map_of_mem hop)

theorem agreeBelow_mono {Q Q' : ℕ} (h : Q ≤ Q') {s s' : PolySampIso.State}
    (hs : AgreeBelow Q' s s') : AgreeBelow Q s s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
  exact ⟨h1, h2, h3, fun q hq => h4 q (lt_of_lt_of_le hq h), h5, h6, h7, h8⟩

theorem finalState_mem_eq (P : PolySampIso.Program) (Q : ℕ) (hP : ∀ op ∈ P, instrPtrOK Q op)
    (s s' : PolySampIso.State) (h : AgreeBelow Q s s') (ω : PolySampIso.Streams) :
    (finalState P s ω).core.mem = (finalState P s' ω).core.mem := by
  have ht : PolySampIso.haltTime P s ω = PolySampIso.haltTime P s' ω := by
    unfold PolySampIso.haltTime
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    rw [(run_agree P Q hP s s' h ω k).2.2.2.2.2.2.1]
  unfold finalState
  rw [ht]
  exact (run_agree P Q hP s s' h ω _).2.2.1


theorem dis12_ofFn_val {β : Type} (n : ℕ) (h : ℕ → β) :
    List.ofFn (fun j : Fin n => h j) = (List.range n).map h := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl

theorem dis12_blocks {β : Type} (N : ℕ → ℕ) (L : ℕ → β) (k : ℕ) :
    ((List.range k).map (fun i => (List.range (N i)).map
      (fun j => L ((∑ r ∈ Finset.range i, N r) + j)))).flatten =
      (List.range (∑ r ∈ Finset.range k, N r)).map L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ih, Finset.sum_range_succ,
      List.range_add, List.map_append, List.map_map]
    simp [Function.comp_def]

theorem dis12_startRow {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    startRow n i = ∑ r ∈ Finset.range i, (if h : r < k then n ⟨r, h⟩ else 0) := by
  unfold startRow
  rw [Finset.sum_filter]
  set f : ℕ → ℕ := fun r => if r < (i : ℕ) then (if h : r < k then n ⟨r, h⟩ else 0) else 0 with hf
  have e1 : (∑ a : Fin k, if a < i then n a else 0) = ∑ a : Fin k, f (a : ℕ) := by
    apply Finset.sum_congr rfl; intro a _
    rw [hf]; dsimp only; rw [dif_pos a.2]
    exact if_congr Fin.lt_def rfl rfl
  rw [e1, Fin.sum_univ_eq_sum_range f k, hf, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext r; simp only [Finset.mem_filter, Finset.mem_range]; constructor
  · intro h; exact h.2
  · intro h; exact ⟨lt_trans h i.2, h⟩

theorem dis12_memList {k : ℕ} (n : Fin k → ℕ) {m : ℕ} (ROW : ℕ → Fin m → ℝ) :
    (List.ofFn fun i => (List.ofFn fun j => List.ofFn (rowsVal n ROW i j)).flatten).flatten =
      ((List.range (∑ i, n i)).map (fun r => List.ofFn (ROW r))).flatten := by
  set N : ℕ → ℕ := fun r => if h : r < k then n ⟨r, h⟩ else 0 with hN
  have hsum : (∑ i, n i) = ∑ r ∈ Finset.range k, N r := by
    rw [show (∑ i, n i) = ∑ i : Fin k, N (i : ℕ) from
      Finset.sum_congr rfl (fun i _ => by simp [hN]), Fin.sum_univ_eq_sum_range N k]
  have hblk : ∀ i : Fin k, (List.ofFn fun j => List.ofFn (rowsVal n ROW i j)) =
      (List.range (N i)).map (fun j => List.ofFn (ROW ((∑ r ∈ Finset.range i, N r) + j))) := by
    intro i
    have hNi : N i = n i := by simp [hN]
    rw [hNi, ← dis12_startRow n i, ← dis12_ofFn_val (n i)]
    rfl
  have h1 : (List.ofFn fun i : Fin k => (List.ofFn fun j => List.ofFn (rowsVal n ROW i j)).flatten)
      = (List.range k).map (fun i => ((List.range (N i)).map
          (fun j => List.ofFn (ROW ((∑ r ∈ Finset.range i, N r) + j)))).flatten) := by
    rw [← dis12_ofFn_val k (fun i => ((List.range (N i)).map
          (fun j => List.ofFn (ROW ((∑ r ∈ Finset.range i, N r) + j)))).flatten)]
    congr 1; funext i; rw [hblk i]
  rw [h1, hsum, ← dis12_blocks N (fun r => List.ofFn (ROW r)) k, List.flatten_flatten, List.map_map]
  rfl


theorem sizes_pos (K' A a : ℕ) (i : Fin (kk K' A)) : 0 < sizes K' A a i := by
  unfold sizes; split_ifs <;> norm_num

theorem sizes_antitone (K' A a : ℕ) (ha : a ≤ A) : Antitone (sizes K' A a) := by
  intro i j hij
  have h : (i : ℕ) ≤ j := hij
  unfold sizes; split_ifs <;> omega

theorem sizes_zero (K' A a : ℕ) (hK : 1 ≤ K') (h0 : 0 < kk K' A) :
    sizes K' A a ⟨0, h0⟩ = 8 := by
  unfold sizes; rw [if_pos (by simp; omega)]

theorem dis12_sizes_sum_nat (K' A a : ℕ) (ha : a ≤ A) :
    ∑ i, sizes K' A a i = 8 * K' + 6 * Bp K' A := by
  set g : ℕ → ℕ := fun r => if r < K' + a then 8 else if r < K' + Bp K' A - a then 6 else 4
    with hg
  have e1 : (∑ i, sizes K' A a i) = ∑ i : Fin (kk K' A), g (i : ℕ) := rfl
  rw [e1, Fin.sum_univ_eq_sum_range g]
  have hk : kk K' A = (K' + a) + (Bp K' A - 2 * a) + a := by
    unfold kk Bp; omega
  rw [hk, Finset.sum_range_add, Finset.sum_range_add]
  have s1 : ∑ x ∈ Finset.range (K' + a), g x = ∑ x ∈ Finset.range (K' + a), 8 :=
    Finset.sum_congr rfl (fun x hx => by
      simp only [Finset.mem_range] at hx; simp only [hg]; rw [if_pos hx])
  have s2 : ∑ x ∈ Finset.range (Bp K' A - 2 * a), g (K' + a + x) =
      ∑ x ∈ Finset.range (Bp K' A - 2 * a), 6 :=
    Finset.sum_congr rfl (fun x hx => by
      simp only [Finset.mem_range] at hx; simp only [hg]
      rw [if_neg (by omega), if_pos (by unfold Bp at hx ⊢; omega)])
  have s3 : ∑ x ∈ Finset.range a, g (K' + a + (Bp K' A - 2 * a) + x) =
      ∑ x ∈ Finset.range a, 4 :=
    Finset.sum_congr rfl (fun x hx => by
      simp only [Finset.mem_range] at hx; simp only [hg]
      rw [if_neg (by omega), if_neg (by unfold Bp; omega)])
  rw [s1, s2, s3]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold Bp; unfold Bp at hk
  have : 2 * a ≤ 3 * A + K' := by omega
  zify [this]
  ring

theorem sizes_sum (K' A a : ℕ) (ha : a ≤ A) :
    ∑ i, (sizes K' A a i : ℝ) = 8 * K' + 6 * Bp K' A := by
  rw [← Nat.cast_sum, dis12_sizes_sum_nat K' A a ha]; push_cast; ring

theorem fdInput_agree (K' A R0 : ℕ) (v : ℕ → Fin R0 → ℝ) (a a' : ℕ) (ha : a ≤ A)
    (ha' : a' ≤ A) :
    AgreeBelow (K' + 2)
      (fdInput (sizes K' A a) (rowsVal (sizes K' A a) (m := mm K' A R0) (ROW R0 v)))
      (fdInput (sizes K' A a') (rowsVal (sizes K' A a') (m := mm K' A R0) (ROW R0 v))) := by
  unfold fdInput initState
  rw [dis12_memList, dis12_memList, dis12_sizes_sum_nat K' A a ha,
    dis12_sizes_sum_nat K' A a' ha']
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  intro q hq
  simp only
  rcases Nat.lt_or_ge q 2 with h2 | h2
  · interval_cases q <;> rfl
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
    have hr : r < K' := by omega
    simp only [List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
      List.nil_append, List.getElem?_ofFn]
    by_cases hrk : r < kk K' A
    · simp only [hrk, dif_pos]
      unfold sizes; rw [if_pos (by simp; omega), if_pos (by simp; omega)]
    · simp [hrk]

end PGDDisproof


open scoped BigOperators ENNReal

namespace PGDDisproof

open ProportionalGroupDivision.Main

theorem dis3a_cb_sq (j : ℕ) : Nat.centralBinom j ^ 2 * (3 * j + 1) ≤ 16 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.succ_mul_centralBinom_succ j
    set c := Nat.centralBinom j
    set d := Nat.centralBinom (j + 1)
    have hpoly : (2 * j + 1) ^ 2 * (3 * j + 4) ≤ 4 * (j + 1) ^ 2 * (3 * j + 1) := by
      ring_nf; omega
    have key : (j + 1) ^ 2 * (d ^ 2 * (3 * (j + 1) + 1)) ≤ (j + 1) ^ 2 * 16 ^ (j + 1) := by
      have e : (j + 1) ^ 2 * (d ^ 2 * (3 * (j + 1) + 1))
          = 4 * ((2 * j + 1) ^ 2 * (3 * j + 4)) * c ^ 2 := by
        have : ((j + 1) * d) ^ 2 = (2 * (2 * j + 1) * c) ^ 2 := by rw [h]
        calc (j + 1) ^ 2 * (d ^ 2 * (3 * (j + 1) + 1))
            = ((j + 1) * d) ^ 2 * (3 * j + 4) := by ring
          _ = (2 * (2 * j + 1) * c) ^ 2 * (3 * j + 4) := by rw [this]
          _ = _ := by ring
      rw [e]
      calc 4 * ((2 * j + 1) ^ 2 * (3 * j + 4)) * c ^ 2
          ≤ 4 * (4 * (j + 1) ^ 2 * (3 * j + 1)) * c ^ 2 := by gcongr
        _ = 16 * (j + 1) ^ 2 * (c ^ 2 * (3 * j + 1)) := by ring
        _ ≤ 16 * (j + 1) ^ 2 * 16 ^ j := by gcongr
        _ = (j + 1) ^ 2 * 16 ^ (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- Sign-normalized subset map. -/
noncomputable def dis3a_T {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ decide (w i < 0))

theorem dis3a_sum_eq {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) :
    (∑ i, (if x i then w i else (0 : ℝ))) =
      (∑ i, (if w i < 0 then w i else 0)) + ∑ i ∈ dis3a_T w x, |w i| := by
  rw [dis3a_T, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hw : w i < 0
  · cases hx : x i <;> simp [hw, abs_of_neg hw]
  · have hw' : 0 ≤ w i := le_of_not_gt hw
    cases hx : x i <;> simp [hw, abs_of_nonneg hw']

theorem dis3a_T_inj {n : ℕ} (w : Fin n → ℝ) : Function.Injective (dis3a_T w) := by
  intro x x' h
  funext i
  have hi : (i ∈ dis3a_T w x) ↔ (i ∈ dis3a_T w x') := by rw [h]
  simp only [dis3a_T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hx : x i <;> cases hx' : x' i <;> cases hd : decide (w i < 0) <;> simp_all

theorem dis3a_window {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 1 / 3 ≤ |w i|) (y : ℝ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter (fun x =>
      y ≤ ∑ i, (if x i then w i else (0 : ℝ)) ∧
        ∑ i, (if x i then w i else (0 : ℝ)) < y + 1 / 3)).card ≤ n.choose (n / 2) := by
  set F := (Finset.univ : Finset (Fin n → Bool)).filter (fun x =>
      y ≤ ∑ i, (if x i then w i else (0 : ℝ)) ∧
        ∑ i, (if x i then w i else (0 : ℝ)) < y + 1 / 3)
  have hcard : (F.image (dis3a_T w)).card = F.card :=
    Finset.card_image_of_injective _ (dis3a_T_inj w)
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (F.image (dis3a_T w))) := by
    intro A hA B hB hne hsub
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hA hB
    obtain ⟨x, hx, rfl⟩ := hA
    obtain ⟨x', hx', rfl⟩ := hB
    have hss : dis3a_T w x ⊂ dis3a_T w x' := Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩
    obtain ⟨a, ha1, ha2⟩ := Finset.exists_of_ssubset hss
    have ha : a ∈ dis3a_T w x' \ dis3a_T w x := Finset.mem_sdiff.2 ⟨ha1, ha2⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    rw [dis3a_sum_eq] at hx hx'
    have hsd := Finset.sum_sdiff hsub (f := fun i => |w i|)
    have hge : |w a| ≤ ∑ i ∈ dis3a_T w x' \ dis3a_T w x, |w i| :=
      Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _) ha
    have := hw a
    linarith [hx.1, hx'.2]
  have hsp := hanti.sperner
  simp only [Fintype.card_fin] at hsp
  rw [hcard] at hsp
  exact hsp

theorem dis3a_cover {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 1 / 3 ≤ |w i|) (L : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun x => |∑ i, (if x i then w i else (0 : ℝ))| ≤ (L : ℝ) / 3)).card
      ≤ (2 * L + 1) * n.choose (n / 2) := by
  set S : (Fin n → Bool) → ℝ := fun x => ∑ i, (if x i then w i else (0 : ℝ)) with hS
  have hsub : (Finset.univ : Finset (Fin n → Bool)).filter (fun x => |S x| ≤ (L : ℝ) / 3) ⊆
      (Finset.range (2 * L + 1)).biUnion (fun l =>
        (Finset.univ : Finset (Fin n → Bool)).filter (fun x =>
          (-(L : ℝ) / 3 + l / 3) ≤ S x ∧ S x < (-(L : ℝ) / 3 + l / 3) + 1 / 3)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [abs_le] at hx
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have h0 : 0 ≤ (S x + L / 3) * 3 := by nlinarith
    refine ⟨⌊(S x + L / 3) * 3⌋₊, ?_, ?_, ?_⟩
    · have : ⌊(S x + L / 3) * 3⌋₊ ≤ 2 * L := Nat.floor_le_of_le (by push_cast; nlinarith)
      omega
    · have := Nat.floor_le h0
      linarith
    · have := Nat.lt_floor_add_one ((S x + L / 3) * 3)
      linarith
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ l ∈ Finset.range (2 * L + 1), n.choose (n / 2) := by
        refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun l _ => ?_))
        exact dis3a_window w hw _
    _ = _ := by simp

theorem lo_count (cs : ℕ) (hcs : 1 ≤ cs) (w : Fin (R0of cs) → ℝ) (hw : ∀ i, 1 / 3 ≤ |w i|) :
    64 * ((Finset.univ : Finset (Fin (R0of cs) → Bool)).filter
      (fun x => |∑ i, (if x i then w i else (0 : ℝ))| ≤ 9 * (cs : ℝ))).card ≤ 2 ^ (R0of cs) := by
  have hc := dis3a_cover w hw (27 * cs)
  have e1 : ((27 * cs : ℕ) : ℝ) / 3 = 9 * (cs : ℝ) := by push_cast; ring
  rw [e1] at hc
  obtain ⟨j, hj⟩ : ∃ j, j = (64 * (54 * cs + 2)) ^ 2 := ⟨_, rfl⟩
  have hR : R0of cs = 2 * j := by rw [hj]; rfl
  have hch : (R0of cs).choose (R0of cs / 2) = Nat.centralBinom j := by
    rw [hR, Nat.centralBinom, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [hch] at hc
  have hsq := dis3a_cb_sq j
  have hle : 64 * (54 * cs + 1) * Nat.centralBinom j ≤ 4 ^ j := by
    have h1 : (64 * (54 * cs + 1) * Nat.centralBinom j) ^ 2 ≤ (4 ^ j) ^ 2 := by
      calc (64 * (54 * cs + 1) * Nat.centralBinom j) ^ 2
          = (64 * (54 * cs + 1)) ^ 2 * Nat.centralBinom j ^ 2 := by ring
        _ ≤ j * Nat.centralBinom j ^ 2 := by
            gcongr; rw [hj]; gcongr; omega
        _ ≤ Nat.centralBinom j ^ 2 * (3 * j + 1) := by
            rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        _ ≤ 16 ^ j := hsq
        _ = (4 ^ j) ^ 2 := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    exact (Nat.pow_le_pow_iff_left (by norm_num) |>.1 h1)
  have h4 : (2 : ℕ) ^ R0of cs = 4 ^ j := by rw [hR, pow_mul]; norm_num
  rw [h4]
  calc 64 * _ ≤ 64 * ((2 * (27 * cs) + 1) * Nat.centralBinom j) := by gcongr
    _ = 64 * (54 * cs + 1) * Nat.centralBinom j := by ring
    _ ≤ 4 ^ j := hle

end PGDDisproof


open scoped BigOperators ENNReal

namespace PGDDisproof

open ProportionalGroupDivision.Main

theorem dis3b_piece {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (B : Finset α) (T : Finset ι) :
    ((Finset.univ : Finset (ι → α)).filter (fun u => ∀ i ∈ T, u i ∈ B)).card
      = B.card ^ T.card * (Fintype.card α) ^ (Fintype.card ι - T.card) := by
  have : (Finset.univ : Finset (ι → α)).filter (fun u => ∀ i ∈ T, u i ∈ B)
      = Fintype.piFinset (fun i => if i ∈ T then B else Finset.univ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · exact h i hi
      · exact Finset.mem_univ _
    · intro h i hi
      simpa [hi] using h i
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_univ]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  · rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
      Finset.card_univ]
    simp

theorem dis3b_bad {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (B : Finset α) (hB : 64 * B.card ≤ Fintype.card α) (L : ℕ) (e : Fin L → ι)
    (he : Function.Injective e) :
    ((Finset.univ : Finset (ι → α)).filter
      (fun u => L < 2 * ((Finset.univ : Finset (Fin L)).filter (fun j => u (e j) ∈ B)).card)).card
        * 4 ^ L ≤ Fintype.card α ^ Fintype.card ι := by
  set a := Fintype.card α
  set n := Fintype.card ι
  set Ss := (Finset.univ : Finset (Finset (Fin L))).filter (fun S => L < 2 * S.card)
  have hsub : (Finset.univ : Finset (ι → α)).filter
      (fun u => L < 2 * ((Finset.univ : Finset (Fin L)).filter (fun j => u (e j) ∈ B)).card) ⊆
      Ss.biUnion (fun S => (Finset.univ : Finset (ι → α)).filter
        (fun u => ∀ i ∈ S.map ⟨e, he⟩, u i ∈ B)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Ss]
    refine ⟨_, hu, ?_⟩
    intro i hi
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact hj
  have hterm : ∀ S ∈ Ss, ((Finset.univ : Finset (ι → α)).filter
        (fun u => ∀ i ∈ S.map ⟨e, he⟩, u i ∈ B)).card * 8 ^ L ≤ a ^ n := by
    intro S hS
    simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [dis3b_piece, Finset.card_map]
    have hsn : S.card ≤ n := by
      have := Finset.card_le_univ (S.map ⟨e, he⟩)
      rwa [Finset.card_map] at this
    have h8 : 8 ^ L ≤ 64 ^ S.card := by
      calc 8 ^ L ≤ 8 ^ (2 * S.card) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 64 ^ S.card := by rw [pow_mul]; norm_num
    calc B.card ^ S.card * a ^ (n - S.card) * 8 ^ L
        ≤ B.card ^ S.card * a ^ (n - S.card) * 64 ^ S.card := Nat.mul_le_mul_left _ h8
      _ = (64 * B.card) ^ S.card * a ^ (n - S.card) := by rw [mul_pow]; ring
      _ ≤ a ^ S.card * a ^ (n - S.card) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB _)
      _ = a ^ n := by rw [← pow_add]; congr 1; omega
  have hcardSs : Ss.card ≤ 2 ^ L := by
    calc Ss.card ≤ (Finset.univ : Finset (Finset (Fin L))).card := Finset.card_filter_le _ _
      _ = 2 ^ L := by simp
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Ss) (t := fun S => (Finset.univ : Finset (ι → α)).filter
        (fun u => ∀ i ∈ S.map ⟨e, he⟩, u i ∈ B))
  have h3 : (∑ S ∈ Ss, ((Finset.univ : Finset (ι → α)).filter
        (fun u => ∀ i ∈ S.map ⟨e, he⟩, u i ∈ B)).card) * 8 ^ L ≤ 2 ^ L * a ^ n := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ S ∈ Ss, a ^ n := Finset.sum_le_sum hterm
      _ = Ss.card * a ^ n := by simp
      _ ≤ 2 ^ L * a ^ n := Nat.mul_le_mul_right _ hcardSs
  have h4 : (8 : ℕ) ^ L = 2 ^ L * 4 ^ L := by rw [← mul_pow]; norm_num
  have h5 := Nat.mul_le_mul_right (8 ^ L) (h1.trans h2)
  rw [h4] at h3 h5
  have h6 : 2 ^ L * (((Finset.univ : Finset (ι → α)).filter
      (fun u => L < 2 * ((Finset.univ : Finset (Fin L)).filter (fun j => u (e j) ∈ B)).card)).card
        * 4 ^ L) ≤ 2 ^ L * a ^ n := by
    calc _ = _ * (2 ^ L * 4 ^ L) := by ring
      _ ≤ _ := h5.trans h3
  exact Nat.le_of_mul_le_mul_left h6 (by positivity)


theorem dis3b_coef (k t c : ℕ) (hk : 3 ≤ k) (ht : t = k / 2) :
    1 / 3 ≤ |(t : ℝ) / k - c| := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (k : ℝ) ≤ 3 * t := by exact_mod_cast (by omega : k ≤ 3 * t)
  have h2 : (2 * t : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * t ≤ k)
  have hlo : (1 : ℝ) / 3 ≤ (t : ℝ) / k := by rw [div_le_div_iff₀ (by norm_num) hkpos]; linarith
  have hhi : (t : ℝ) / k ≤ 1 / 2 := by rw [div_le_div_iff₀ hkpos (by norm_num)]; linarith
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp only [Nat.cast_zero, sub_zero]; rw [abs_of_nonneg (by linarith)]; exact hlo
  · have : (1 : ℝ) ≤ c := by exact_mod_cast hc
    rw [abs_of_neg (by linarith)]; linarith

theorem dis3b_growth (A C : ℕ) (hC : C ≤ A) : 2 * A * C < 4 ^ (A + 3) := by
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ (A + 3) = 64 * (2 ^ A * 2 ^ A) := by
    rw [← mul_pow, pow_add]; norm_num; ring
  rw [h4]
  have : A * A < 2 ^ A * 2 ^ A := Nat.mul_lt_mul'' hA hA
  calc 2 * A * C ≤ 2 * A * A := Nat.mul_le_mul_left _ hC
    _ < 64 * (2 ^ A * 2 ^ A) := by nlinarith

theorem robust_exists (cs : ℕ) (hcs : 1 ≤ cs) :
    ∃ R0 : ℕ, 0 < R0 ∧ ∃ A0 : ℕ, ∀ A K' : ℕ, A0 ≤ A → K' ≤ A →
      ∃ v : ℕ → Fin R0 → ℝ, (∀ p i, v p i = 0 ∨ v p i = 1) ∧ Robust K' A R0 cs v := by
  classical
  have hR0pos : 0 < R0of cs := by unfold R0of; positivity
  refine ⟨R0of cs, hR0pos, (R0of cs + 8 * cs + 1) ^ R0of cs, ?_⟩
  intro A K' hA hK
  set R0 := R0of cs with hR0
  set M := R0 + 8 * cs with hM
  set C := (M + 1) ^ R0 with hC
  have hC1 : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  have hA1 : 1 ≤ A := le_trans hC1 hA
  set L := A + 3 with hL
  set N := 4 * K' + 3 * Bp K' A + A + 3 with hN
  have hNpos : 0 < N := by omega
  set k := kk K' A with hk
  set t := tt K' A with ht
  have hk3 : 3 ≤ k := by simp only [hk, kk, Bp]; omega
  let w : (Fin R0 → ℕ) → Fin R0 → ℝ := fun c i => (t : ℝ) / k - c i
  let Bal : (Fin R0 → ℕ) → Finset (Fin R0 → Bool) := fun c =>
    Finset.univ.filter (fun x => |∑ i, (if x i then w c i else (0 : ℝ))| ≤ 9 * (cs : ℝ))
  have hBal : ∀ c, 64 * (Bal c).card ≤ Fintype.card (Fin R0 → Bool) := by
    intro c
    have := lo_count cs hcs (w c) (fun i => dis3b_coef k t (c i) hk3 rfl)
    simpa [Fintype.card_fun] using this
  let e : ℕ → Fin L → Fin N := fun h j => ⟨(4 * K' + 3 * h + j) % N, Nat.mod_lt _ hNpos⟩
  have he : ∀ h, h < Bp K' A - A → Function.Injective (e h) := by
    intro h hh j j' hjj
    simp only [e, Fin.mk.injEq] at hjj
    have hj := j.2; have hj' := j'.2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hjj
    exact Fin.ext (by omega)
  let Hs := Finset.Ico A (Bp K' A - A)
  let Cs := Fintype.piFinset (fun _ : Fin R0 => Finset.range (M + 1))
  let bad : ℕ → (Fin R0 → ℕ) → Finset (Fin N → (Fin R0 → Bool)) := fun h c =>
    Finset.univ.filter (fun u =>
      L < 2 * ((Finset.univ : Finset (Fin L)).filter (fun j => u (e h j) ∈ Bal c)).card)
  have hbad : ∀ h ∈ Hs, ∀ c, (bad h c).card * 4 ^ L ≤ Fintype.card (Fin R0 → Bool) ^ N := by
    intro h hh c
    have := dis3b_bad (Bal c) (hBal c) L (e h) (he h (Finset.mem_Ico.1 hh).2)
    simpa [Fintype.card_fin] using this
  set X := Fintype.card (Fin R0 → Bool) ^ N with hX
  have hXpos : 0 < X := by positivity
  have hpairs : (Hs ×ˢ Cs).card < 4 ^ L := by
    rw [Finset.card_product, Fintype.card_piFinset]
    simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Hs,
      Nat.card_Ico]
    have hb : Bp K' A - A - A ≤ 2 * A := by simp only [Bp]; omega
    calc (Bp K' A - A - A) * (M + 1) ^ R0 ≤ 2 * A * C := Nat.mul_le_mul_right _ hb
      _ < 4 ^ L := dis3b_growth A C hA
  have hU : ((Hs ×ˢ Cs).biUnion (fun hc => bad hc.1 hc.2)).card < X := by
    have h1 := Finset.card_biUnion_le (s := Hs ×ˢ Cs) (t := fun hc => bad hc.1 hc.2)
    have h2 : (∑ hc ∈ Hs ×ˢ Cs, (bad hc.1 hc.2).card) * 4 ^ L ≤ (Hs ×ˢ Cs).card * X := by
      rw [Finset.sum_mul]
      calc _ ≤ ∑ hc ∈ Hs ×ˢ Cs, X :=
            Finset.sum_le_sum (fun hc hm => hbad hc.1 (Finset.mem_product.1 hm).1 hc.2)
        _ = _ := by simp
    have h3 : (Hs ×ˢ Cs).card * X < 4 ^ L * X := Nat.mul_lt_mul_of_pos_right hpairs hXpos
    have h4 : (∑ hc ∈ Hs ×ˢ Cs, (bad hc.1 hc.2).card) < X := by
      by_contra hcon
      push Not at hcon
      have := Nat.mul_le_mul_right (4 ^ L) hcon
      linarith
    exact lt_of_le_of_lt h1 h4
  have hcardU : ((Finset.univ : Finset (Fin N → (Fin R0 → Bool)))).card = X := by
    simp [hX, Fintype.card_fun]
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card (hU.trans_le hcardU.ge)
  refine ⟨fun p i => if hp : p < N then (if u ⟨p, hp⟩ i then 1 else 0) else 0, ?_, ?_⟩
  · intro p i
    by_cases hp : p < N
    · simp only [hp, dite_true]; split_ifs <;> simp
    · simp [hp]
  · intro h hAh hhB c hct hsum
    have hcM : c ∈ Cs := by
      simp only [Cs, Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have htk : (t : ℝ) / k ≤ 1 := by
        rw [div_le_one hkpos]; exact_mod_cast (by simp only [ht, tt]; omega : t ≤ k)
      have hci : (c i : ℝ) ≤ ∑ j, (c j : ℝ) :=
        Finset.single_le_sum (f := fun j => (c j : ℝ)) (fun j _ => Nat.cast_nonneg _)
          (Finset.mem_univ i)
      have hR : (R0 : ℝ) * t / k ≤ R0 := by
        rw [mul_div_assoc]
        calc (R0 : ℝ) * (t / k) ≤ R0 * 1 := by gcongr
          _ = R0 := mul_one _
      have : (c i : ℝ) ≤ (M : ℝ) := by
        simp only [hM, Nat.cast_add, Nat.cast_mul]; push_cast; linarith
      have : c i ≤ M := by exact_mod_cast this
      omega
    have hnot : ¬ L < 2 * ((Finset.univ : Finset (Fin L)).filter
        (fun j => u (e h j) ∈ Bal c)).card := by
      intro hlt
      apply hu
      simp only [Finset.mem_biUnion, Finset.mem_product]
      refine ⟨(h, c), ⟨Finset.mem_Ico.2 ⟨hAh, hhB⟩, hcM⟩, ?_⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt
    push Not at hnot
    have hle : ((Finset.range (A + 3)).filter (fun j =>
        |∑ i, (fun p i => if hp : p < N then (if u ⟨p, hp⟩ i then (1 : ℝ) else 0) else 0)
          (4 * K' + 3 * h + j) i * ((tt K' A : ℝ) / kk K' A - c i)| ≤ 9 * cs)).card ≤
        ((Finset.univ : Finset (Fin L)).filter (fun j => u (e h j) ∈ Bal c)).card := by
      apply Finset.card_le_card_of_injOn (fun j => (⟨j % L, Nat.mod_lt _ (by omega)⟩ : Fin L))
      · intro j hj
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
        obtain ⟨hjL, hj⟩ := hj
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        have hpN : 4 * K' + 3 * h + j < N := by simp only [hN, Bp] at hhB ⊢; omega
        simp only [hpN, dite_true] at hj
        simp only [Bal, Finset.mem_filter, Finset.mem_univ, true_and, e, w]
        have hfin : (⟨(4 * K' + 3 * h + j % L) % N, Nat.mod_lt _ hNpos⟩ : Fin N) =
            ⟨4 * K' + 3 * h + j, hpN⟩ := by
          apply Fin.ext
          simp only
          rw [Nat.mod_eq_of_lt (show j < L by omega), Nat.mod_eq_of_lt hpN]
        simp only [hfin]
        convert hj using 3
        split_ifs <;> simp [ht, hk]
      · intro j hj j' hj' hjj
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj hj'
        simp only [Fin.mk.injEq] at hjj
        rwa [Nat.mod_eq_of_lt (show j < L by omega), Nat.mod_eq_of_lt (show j' < L by omega)]
          at hjj
    simp only [hL] at hnot
    omega

end PGDDisproof


open scoped BigOperators ENNReal

namespace PGDDisproof

open ProportionalGroupDivision.Main

def dis4cnt {m : ℕ} (R0 : ℕ) (B : Finset (Fin m)) (i : Fin R0) : ℕ :=
  (B.filter (fun x : Fin m => (x : ℕ) % R0 = (i : ℕ))).card

theorem dis4_sum_res {m R0 : ℕ} (hR0 : 0 < R0) (u : Fin R0 → ℝ) (B : Finset (Fin m)) :
    ∑ x ∈ B, u ⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩ = ∑ i, (dis4cnt R0 B i : ℝ) * u i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := B) (t := (Finset.univ : Finset (Fin R0)))
    (g := fun x : Fin m => (⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩ : Fin R0))
    (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => u i) (fun x hx => by
    rw [Finset.mem_filter] at hx; rw [hx.2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold dis4cnt
  have hf : B.filter (fun x : Fin m => (⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩ : Fin R0) = i)
      = B.filter (fun x : Fin m => (x : ℕ) % R0 = (i : ℕ)) :=
    Finset.filter_congr (fun x _ => Fin.ext_iff)
  rw [hf]

theorem dis4_sum_cnt {m R0 : ℕ} (hR0 : 0 < R0) (B : Finset (Fin m)) :
    ∑ l, dis4cnt R0 B l = B.card := by
  unfold dis4cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin m => (⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩ : Fin R0))
    (t := Finset.univ) (fun x _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hf : B.filter (fun x : Fin m => (⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩ : Fin R0) = i)
      = B.filter (fun x : Fin m => (x : ℕ) % R0 = (i : ℕ)) :=
    Finset.filter_congr (fun x _ => Fin.ext_iff)
  rw [← hf]

theorem dis4_cnt_univ (R0 t : ℕ) (hR0 : 0 < R0) (i : Fin R0) :
    dis4cnt R0 (Finset.univ : Finset (Fin (R0 * t))) i = t := by
  unfold dis4cnt
  conv_rhs => rw [← Finset.card_range t]
  refine Finset.card_bij' (i := fun (x : Fin (R0 * t)) _ => (x : ℕ) / R0)
    (j := fun (q : ℕ) hq => (⟨i + R0 * q, by
      have := Finset.mem_range.mp hq
      have h2 : R0 * (q + 1) ≤ R0 * t := Nat.mul_le_mul_left _ this
      have := i.isLt
      rw [Nat.mul_succ] at h2; omega⟩ : Fin (R0 * t)))
    (hi := ?hi) (hj := ?hj) (left_inv := ?l) (right_inv := ?r)
  case hi =>
    intro x hx
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hR0]
    have := x.isLt; linarith [Nat.mul_comm R0 t]
  case hj =>
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  case l =>
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    apply Fin.ext
    simp only
    have := Nat.mod_add_div (x : ℕ) R0
    omega
  case r =>
    intro q hq
    simp only
    rw [Nat.add_mul_div_left _ _ hR0, Nat.div_eq_of_lt i.isLt, zero_add]

theorem dis4_step1 {m R0 t k : ℕ} (hR0 : 0 < R0)
    (hcnt : ∀ i : Fin R0, dis4cnt R0 (Finset.univ : Finset (Fin m)) i = t)
    (u : Fin R0 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) (B C : Finset (Fin m)) (cs : ℕ)
    (hC : C.card ≤ cs)
    (h : (∑ x : Fin m, u ⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩) / (k : ℝ)
        - ∑ x ∈ C, u ⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩
        ≤ ∑ x ∈ B, u ⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩) :
    ∑ i, u i * ((t : ℝ) / k - dis4cnt R0 B i) ≤ cs := by
  have hCle : ∑ x ∈ C, u ⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩ ≤ cs := by
    calc _ ≤ ∑ x ∈ C, (1 : ℝ) := Finset.sum_le_sum (fun x _ => (hu _).2)
      _ = C.card := by simp
      _ ≤ cs := by exact_mod_cast hC
  rw [dis4_sum_res hR0 u B, dis4_sum_res hR0 u Finset.univ] at h
  simp only [hcnt] at h
  have e : ∑ i, u i * ((t : ℝ) / k - dis4cnt R0 B i)
      = (∑ i, (t : ℝ) * u i) / k - ∑ i, (dis4cnt R0 B i : ℝ) * u i := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  linarith

noncomputable def dis4u {R0 : ℕ} (v : ℕ → Fin R0 → ℝ) (r : ℕ) (l : Fin R0) : ℝ :=
  if r % 2 = 0 then v (r / 2) l else 1 - v (r / 2) l

theorem dis4_ROW {R0 : ℕ} (hR0 : 0 < R0) (v : ℕ → Fin R0 → ℝ) {m : ℕ} (r : ℕ) (x : Fin m) :
    ROW R0 v r x = dis4u v r ⟨(x : ℕ) % R0, Nat.mod_lt _ hR0⟩ := by
  unfold ROW dis4u; rw [dif_pos hR0]

theorem dis4u_even {R0 : ℕ} (v : ℕ → Fin R0 → ℝ) (p : ℕ) : dis4u v (2 * p) = v p := by
  funext l; unfold dis4u; rw [if_pos (by omega), show 2 * p / 2 = p by omega]

theorem dis4u_odd {R0 : ℕ} (v : ℕ → Fin R0 → ℝ) (p : ℕ) :
    dis4u v (2 * p + 1) = fun l => 1 - v p l := by
  funext l; unfold dis4u; rw [if_neg (by omega), show (2 * p + 1) / 2 = p by omega]

theorem dis4_agent {k : ℕ} (n : Fin k → ℕ) {R0 t m : ℕ} (hR0 : 0 < R0)
    (hcnt : ∀ i : Fin R0, dis4cnt R0 (Finset.univ : Finset (Fin m)) i = t)
    (v : ℕ → Fin R0 → ℝ) (hv : ∀ p i, 0 ≤ v p i ∧ v p i ≤ 1) (σ : Fin m → Fin k)
    (c cs : ℕ) (hc : c ≤ cs) (hP : IsPROP c (rowsVal n (ROW R0 v)) σ) (i : Fin k)
    (j : ℕ) (hj : j < n i) :
    ∑ l, dis4u v (startRow n i + j) l * ((t : ℝ) / k - dis4cnt R0 (bundle σ i) l) ≤ cs := by
  obtain ⟨C, -, hCc, hval⟩ := hP i ⟨j, hj⟩
  apply dis4_step1 hR0 hcnt _ _ (bundle σ i) C cs (hCc.trans hc)
  · simp only [value, rowsVal, dis4_ROW hR0] at hval
    exact hval
  · intro l; unfold dis4u; split_ifs
    · exact hv _ _
    · constructor <;> linarith [hv (startRow n i + j) l, hv ((startRow n i + j) / 2) l]

theorem dis4_pair {k : ℕ} (n : Fin k → ℕ) {R0 t m : ℕ} (hR0 : 0 < R0)
    (hcnt : ∀ i : Fin R0, dis4cnt R0 (Finset.univ : Finset (Fin m)) i = t)
    (v : ℕ → Fin R0 → ℝ) (hv : ∀ p i, 0 ≤ v p i ∧ v p i ≤ 1) (σ : Fin m → Fin k)
    (c cs : ℕ) (hc : c ≤ cs) (hP : IsPROP c (rowsVal n (ROW R0 v)) σ) (g : Fin k)
    (hg : 2 ≤ n g) (p : ℕ) (hp : startRow n g = 2 * p) :
    ∑ l, v p l * ((t : ℝ) / k - dis4cnt R0 (bundle σ g) l) ≤ cs ∧
    ∑ l, (1 - v p l) * ((t : ℝ) / k - dis4cnt R0 (bundle σ g) l) ≤ cs := by
  have h0 := dis4_agent n hR0 hcnt v hv σ c cs hc hP g 0 (by omega)
  have h1 := dis4_agent n hR0 hcnt v hv σ c cs hc hP g 1 (by omega)
  rw [hp, add_zero, dis4u_even] at h0
  rw [hp, dis4u_odd] at h1
  exact ⟨h0, h1⟩

theorem dis4_startRow_eq {k : ℕ} (s : ℕ → ℕ) (g : Fin k) :
    startRow (fun i : Fin k => s i) g = ∑ i ∈ Finset.range g, s i := by
  unfold startRow
  rw [Finset.sum_filter]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < (g : ℕ) then s i else 0) k,
    ← Finset.sum_filter]
  congr 1
  ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := g.isLt; omega

theorem dis4_sum_s (K' B a : ℕ) : ∀ N, N ≤ K' + B - a →
    ∑ i ∈ Finset.range N, (if i < K' + a then 8 else if i < K' + B - a then 6 else 4)
      = if N ≤ K' + a then 8 * N else 8 * (K' + a) + 6 * (N - K' - a)
  | 0, _ => by simp
  | N + 1, h => by
    rw [Finset.sum_range_succ, dis4_sum_s K' B a N (by omega)]
    split_ifs <;> omega

theorem dis4_startRow_even {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 2 ∣ n i) (g : Fin k) :
    2 ∣ startRow n g :=
  Finset.dvd_sum (fun i _ => hn i)

theorem dis4_sizes_even (K' A a : ℕ) (i : Fin (kk K' A)) : 2 ∣ sizes K' A a i := by
  unfold sizes; split_ifs <;> norm_num

theorem dis4_sizes_ge (K' A a : ℕ) (i : Fin (kk K' A)) : 2 ≤ sizes K' A a i := by
  unfold sizes; split_ifs <;> norm_num

theorem dis4_startRow_mid (K' A a : ℕ) (ha : a ≤ A) (g : Fin (kk K' A))
    (hg1 : K' + A ≤ (g : ℕ)) (hg2 : (g : ℕ) < 2 * K' + 2 * A) :
    startRow (sizes K' A a) g = 2 * (4 * K' + 3 * ((g : ℕ) - K') + a) := by
  have e : startRow (sizes K' A a) g = ∑ i ∈ Finset.range g,
      (if i < K' + a then 8 else if i < K' + Bp K' A - a then 6 else 4) :=
    dis4_startRow_eq (fun j : ℕ => if j < K' + a then 8 else if j < K' + Bp K' A - a then 6 else 4) g
  rw [e, dis4_sum_s K' (Bp K' A) a _ (by unfold Bp; omega)]
  split_ifs <;> omega

theorem dis4_sizes_mid (K' A a : ℕ) (ha : a ≤ A) (g : Fin (kk K' A))
    (hg1 : K' + A ≤ (g : ℕ)) (hg2 : (g : ℕ) < 2 * K' + 2 * A) : sizes K' A a g = 6 := by
  unfold sizes Bp; rw [if_neg (by omega), if_pos (by omega)]

theorem dis4_W_sum {R0 m k t : ℕ} (B : Finset (Fin m)) :
    ∑ l : Fin R0, ((t : ℝ) / k - dis4cnt R0 B l)
      = (R0 : ℝ) * t / k - ∑ l : Fin R0, (dis4cnt R0 B l : ℝ) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem dis4_split {R0 : ℕ} (w x : Fin R0 → ℝ) :
    ∑ l, x l * w l + ∑ l, (1 - x l) * w l = ∑ l, w l := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun l _ => by ring)

open Classical in
theorem core_count (K' A R0 cs : ℕ) (v : ℕ → Fin R0 → ℝ) (hR0 : 0 < R0) (hcs : 1 ≤ cs)
    (hA : 6 ≤ A) (hv : ∀ p i, 0 ≤ v p i ∧ v p i ≤ 1) (hrob : Robust K' A R0 cs v)
    (σ : Fin (mm K' A R0) → Fin (kk K' A)) :
    3 * ((Finset.range (A + 1)).filter (fun a => ∃ c : ℕ, 0 < c ∧ c ≤ cs ∧
      IsPROP c (rowsVal (sizes K' A a) (m := mm K' A R0) (ROW R0 v)) σ)).card < 2 * (A + 1) := by
  set S := (Finset.range (A + 1)).filter (fun a => ∃ c : ℕ, 0 < c ∧ c ≤ cs ∧
      IsPROP c (rowsVal (sizes K' A a) (m := mm K' A R0) (ROW R0 v)) σ) with hS
  rcases S.eq_empty_or_nonempty with hSe | ⟨a0, ha0⟩
  · rw [hSe]; simp
  have hk : kk K' A = 2 * K' + 3 * A := by unfold kk Bp; ring
  have hkpos : (0 : ℝ) < (kk K' A : ℝ) := by exact_mod_cast (show 0 < kk K' A by omega)
  have hcnt : ∀ i : Fin R0, dis4cnt R0 (Finset.univ : Finset (Fin (mm K' A R0))) i = tt K' A :=
    fun i => dis4_cnt_univ R0 (tt K' A) hR0 i
  have hcsR : (1 : ℝ) ≤ cs := by exact_mod_cast hcs
  -- deficit of group g
  set D : Fin (kk K' A) → ℝ := fun g =>
    (R0 : ℝ) * (tt K' A) / (kk K' A) - ∑ l : Fin R0, (dis4cnt R0 (bundle σ g) l : ℝ) with hD
  have hDW : ∀ g, ∑ l : Fin R0, ((tt K' A : ℝ) / (kk K' A) - dis4cnt R0 (bundle σ g) l) = D g :=
    fun g => dis4_W_sum _
  -- total
  have hDsum : ∑ g, D g = 0 := by
    have h1 : ∀ g, ∑ l : Fin R0, (dis4cnt R0 (bundle σ g) l : ℝ) = ((bundle σ g).card : ℝ) := by
      intro g; rw [← dis4_sum_cnt hR0 (bundle σ g)]; push_cast; rfl
    have h2 : ∑ g, (bundle σ g).card = mm K' A R0 := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (mm K' A R0))))
        (t := Finset.univ) (f := σ) (fun x _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact this.symm
    simp only [hD, Finset.sum_sub_distrib, h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ∑ g, ((bundle σ g).card : ℝ) = (R0 : ℝ) * (tt K' A) := by
      rw [← Nat.cast_sum, h2]; unfold mm; push_cast; ring
    rw [h3]; field_simp; ring
  -- upper bound from instance a0
  obtain ⟨ha0r, c0, hc0pos, hc0, hP0⟩ := Finset.mem_filter.mp ha0
  have ha0A : a0 ≤ A := by have := Finset.mem_range.mp ha0r; omega
  have hDle : ∀ g, D g ≤ 2 * cs := by
    intro g
    have hev := dis4_startRow_even (sizes K' A a0) (dis4_sizes_even K' A a0) g
    obtain ⟨h0, h1⟩ := dis4_pair (sizes K' A a0) hR0 hcnt v hv σ c0 cs hc0 hP0 g
      (dis4_sizes_ge K' A a0 g) (startRow (sizes K' A a0) g / 2)
      (Nat.mul_div_cancel' hev).symm
    have := dis4_split (fun l => (tt K' A : ℝ) / (kk K' A) - dis4cnt R0 (bundle σ g) l)
      (v (startRow (sizes K' A a0) g / 2))
    rw [hDW g] at this
    linarith
  -- a middle group with small excess
  have hmid : ∃ g : Fin (kk K' A), K' + A ≤ (g : ℕ) ∧ (g : ℕ) < 2 * K' + 2 * A ∧
      -(8 * cs : ℝ) ≤ D g := by
    by_contra hcon
    push Not at hcon
    set N := Finset.univ.filter (fun g : Fin (kk K' A) => D g < -(8 * cs : ℝ)) with hN
    have hNcard : A + K' ≤ N.card := by
      have := Finset.card_le_card_of_injOn (s := Finset.range (A + K')) (t := N)
        (fun h : ℕ => (⟨min (K' + A + h) (kk K' A - 1), by omega⟩ : Fin (kk K' A)))
        (by
          intro h hh
          have hh' := Finset.mem_range.mp hh
          rw [Finset.mem_coe, hN, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hcon _ ?_ ?_⟩ <;> simp only <;> omega)
        (by
          intro x hx y hy hxy
          have hx' := Finset.mem_range.mp hx
          have hy' := Finset.mem_range.mp hy
          have := congrArg Fin.val hxy
          simp only at this
          omega)
      simpa using this
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (kk K' A)))
      (fun g => D g < -(8 * cs : ℝ)) D
    rw [hDsum] at hsplit
    have hcards := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (kk K' A)))) (fun g => D g < -(8 * cs : ℝ))
    rw [Finset.card_univ, Fintype.card_fin] at hcards
    set M := Finset.univ.filter (fun g : Fin (kk K' A) => ¬ D g < -(8 * cs : ℝ)) with hM
    have hs1 : ∑ g ∈ N, D g ≤ N.card * (-(8 * cs : ℝ)) := by
      have := Finset.sum_le_sum (s := N) (fun g hg => (Finset.mem_filter.mp hg).2.le)
      simpa [mul_comm] using this
    have hs2 : ∑ g ∈ M, D g ≤ M.card * (2 * cs : ℝ) := by
      have := Finset.sum_le_sum (s := M) (fun g _ => hDle g)
      simpa [mul_comm] using this
    have hreal : (8 : ℝ) * N.card ≤ 2 * M.card := by
      have h4 : (0 : ℝ) ≤ cs * (2 * M.card - 8 * N.card) := by
        have e : (cs : ℝ) * (2 * M.card - 8 * N.card)
            = M.card * (2 * cs) + N.card * (-(8 * cs)) := by ring
        rw [e]; linarith
      by_contra hneg
      push Not at hneg
      have : (cs : ℝ) * (2 * M.card - 8 * N.card) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have hnat : 8 * N.card ≤ 2 * M.card := by exact_mod_cast hreal
    omega
  obtain ⟨g, hg1, hg2, hgD⟩ := hmid
  have hrob' := hrob ((g : ℕ) - K') (by omega) (by unfold Bp; omega)
    (fun l => dis4cnt R0 (bundle σ g) l)
    (fun l => by
      have := Finset.card_le_card (Finset.filter_subset_filter
        (fun x : Fin (mm K' A R0) => (x : ℕ) % R0 = (l : ℕ)) (Finset.subset_univ (bundle σ g)))
      have h' := hcnt l
      unfold dis4cnt at h' ⊢
      omega)
    (by
      have := hDW g
      simp only [hD] at hgD
      linarith)
  have hsub : S.card ≤ ((Finset.range (A + 3)).filter (fun j =>
      |∑ i, v (4 * K' + 3 * ((g : ℕ) - K') + j) i *
        ((tt K' A : ℝ) / kk K' A - ((dis4cnt R0 (bundle σ g) i : ℕ) : ℝ))| ≤ 9 * cs)).card := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨har, c, hcpos, hc, hP⟩ := Finset.mem_filter.mp ha
    have haA : a ≤ A := by have := Finset.mem_range.mp har; omega
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    obtain ⟨h0, h1⟩ := dis4_pair (sizes K' A a) hR0 hcnt v hv σ c cs hc hP g
      (dis4_sizes_ge K' A a g) _ (dis4_startRow_mid K' A a haA g hg1 hg2)
    have := dis4_split (fun l => (tt K' A : ℝ) / (kk K' A) - dis4cnt R0 (bundle σ g) l)
      (v (4 * K' + 3 * ((g : ℕ) - K') + a))
    rw [hDW g] at this
    rw [abs_le]
    constructor <;> linarith
  omega

end PGDDisproof

open scoped BigOperators ENNReal
namespace PGDDisproof
open ProportionalGroupDivision.Main


theorem dis5_F_le (K' A a : ℕ) (ha : a ≤ A) (hK : 1 ≤ K') (h0 : 0 < kk K' A) :
    Real.sqrt ((∑ i, (sizes K' A a i : ℝ)) / (kk K' A : ℕ) *
      (Real.log ((sizes K' A a ⟨0, h0⟩ : ℝ) * (kk K' A : ℕ) / ∑ i, (sizes K' A a i : ℝ)) ^ 3 + 1))
      ≤ 3 := by
  rw [sizes_sum K' A a ha, sizes_zero K' A a hK h0]
  have hk : ((kk K' A : ℕ) : ℝ) = K' + Bp K' A := by simp [kk]
  rw [hk]
  have hK' : (1 : ℝ) ≤ K' := by exact_mod_cast hK
  have hB : (0 : ℝ) ≤ Bp K' A := by positivity
  set x : ℝ := (K' : ℝ)
  set y : ℝ := (Bp K' A : ℝ)
  have hS : 0 < 8 * x + 6 * y := by linarith
  have hratio_le : (8 * x + 6 * y) / (x + y) ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hq1 : 1 ≤ ((8 : ℕ) : ℝ) * (x + y) / (8 * x + 6 * y) := by
    rw [le_div_iff₀ hS]; push_cast; linarith
  have hq2 : ((8 : ℕ) : ℝ) * (x + y) / (8 * x + 6 * y) ≤ 4 / 3 := by
    rw [div_le_iff₀ hS]; push_cast; linarith
  set q := ((8 : ℕ) : ℝ) * (x + y) / (8 * x + 6 * y)
  have hl0 : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hl1 : Real.log q ≤ 1 / 3 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < q); linarith
  have hl3 : Real.log q ^ 3 ≤ 1 / 27 := by
    calc Real.log q ^ 3 ≤ (1 / 3) ^ 3 := by gcongr
      _ = 1 / 27 := by norm_num
  have hr0 : 0 ≤ (8 * x + 6 * y) / (x + y) := by positivity
  rw [Real.sqrt_le_left (by norm_num)]
  calc (8 * x + 6 * y) / (x + y) * (Real.log q ^ 3 + 1) ≤ 8 * (1 / 27 + 1) := by
        apply mul_le_mul hratio_le (by linarith) (by positivity) (by norm_num)
    _ ≤ 3 ^ 2 := by norm_num

theorem dis5_tape_prob : MeasureTheory.IsProbabilityMeasure PolySampIso.tape := by
  unfold PolySampIso.tape
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure (one_pos (α := ℝ))
  infer_instance

end PGDDisproof

open PGDDisproof in
theorem solution : ¬ (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∃ P : PolySampIso.Program, ProportionalGroupDivision.Main.InFragment P ∧ ∃ c₀ e : ℕ,
      ∀ (k : ℕ) (hk : 2 ≤ k) (n : Fin k → ℕ), Antitone n → (∀ i, 0 < n i) →
        ENNReal.ofReal (a * Real.sqrt ((∑ i, (n i : ℝ)) / k)) ≤
          ((ProportionalGroupDivision.Main.PROP n : ℕ∞) : ℝ≥0∞) ∧
        ((ProportionalGroupDivision.Main.PROP n : ℕ∞) : ℝ≥0∞) ≤
          ENNReal.ofReal (b * Real.sqrt ((∑ i, (n i : ℝ)) / k *
          (Real.log ((n ⟨0, by omega⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ^ 3 + 1))) ∧
        ∀ (m : ℕ) (μ : ProportionalGroupDivision.Main.Valuation n m),
          ProportionalGroupDivision.Main.IsNonneg μ →
          (∀ ω, ProportionalGroupDivision.Main.HaltsWithin P
            (ProportionalGroupDivision.Main.fdInput n μ) ω
            ((c₀ : ℝ) * ((∑ i, (n i : ℝ)) + m + k + 1) ^ e)) ∧
          ∃ E : Set PolySampIso.Streams, MeasurableSet E ∧ (2 / 3 : ℝ≥0∞) ≤ PolySampIso.tape E ∧
            ∀ ω ∈ E, ∃ σ : Fin m → Fin k,
              (∀ g : Fin m, ProportionalGroupDivision.Main.outCell
                (ProportionalGroupDivision.Main.finalState P
                  (ProportionalGroupDivision.Main.fdInput n μ) ω) g = ((σ g : ℕ) : ℝ)) ∧
              ∃ c : ℕ, 0 < c ∧
                (c : ℝ) ≤ b * Real.sqrt ((∑ i, (n i : ℝ)) / k *
                  (Real.log ((n ⟨0, by omega⟩ : ℝ) * k / ∑ i, (n i : ℝ)) ^ 3 + 1)) ∧
                ProportionalGroupDivision.Main.IsPROP c μ σ) := by
  open ProportionalGroupDivision.Main in
  rintro ⟨a, b, -, hb, P, -, c₀, e, H⟩
  classical
  set cs : ℕ := ⌈3 * b⌉₊ with hcs_def
  have hcs : 1 ≤ cs := Nat.one_le_iff_ne_zero.mpr (by
    rw [hcs_def]; exact (Nat.ceil_pos.mpr (by linarith)).ne')
  obtain ⟨Q, hQ⟩ := exists_ptr_bound P
  obtain ⟨R0, hR0, A0, hA0⟩ := robust_exists cs hcs
  set K' : ℕ := Q + 1 with hK'
  set A : ℕ := A0 + K' + 6 with hA
  obtain ⟨v, hv01, hrob⟩ := hA0 A K' (by omega) (by omega)
  have hv : ∀ p i, 0 ≤ v p i ∧ v p i ≤ 1 := by
    intro p i; rcases hv01 p i with h | h <;> rw [h] <;> norm_num
  have hk : 2 ≤ kk K' A := by simp only [kk, Bp]; omega
  have hk0 : 0 < kk K' A := by omega
  -- the instances
  let μ : (a : ℕ) → Valuation (sizes K' A a) (mm K' A R0) := fun a =>
    rowsVal (sizes K' A a) (m := mm K' A R0) (ROW R0 v)
  have hμ : ∀ a, IsNonneg (μ a) := by
    intro a i j g
    simp only [μ, rowsVal, ROW, dif_pos hR0]
    split_ifs <;> linarith [hv ((startRow (sizes K' A a) i + j) / 2)
      ⟨(g : ℕ) % R0, Nat.mod_lt _ hR0⟩]
  have hagree : ∀ a, a ≤ A → ∀ ω, (finalState P (fdInput (sizes K' A a) (μ a)) ω).core.mem =
      (finalState P (fdInput (sizes K' A 0) (μ 0)) ω).core.mem := by
    intro a ha ω
    exact finalState_mem_eq P Q hQ _ _
      (agreeBelow_mono (by omega) (fdInput_agree K' A R0 v a 0 ha (Nat.zero_le _))) ω
  have key : ∀ a : Fin (A + 1), ∃ E : Set PolySampIso.Streams, MeasurableSet E ∧
      (2 / 3 : ℝ≥0∞) ≤ PolySampIso.tape E ∧ ∀ ω ∈ E, ∃ σ : Fin (mm K' A R0) → Fin (kk K' A),
        (∀ g : Fin (mm K' A R0), outCell (finalState P (fdInput (sizes K' A 0) (μ 0)) ω) g =
          ((σ g : ℕ) : ℝ)) ∧ ∃ c : ℕ, 0 < c ∧ c ≤ cs ∧ IsPROP c (μ a) σ := by
    intro a
    have ha : (a : ℕ) ≤ A := Nat.lt_succ_iff.mp a.2
    obtain ⟨-, -, H3⟩ := H (kk K' A) hk (sizes K' A a) (sizes_antitone K' A a ha)
      (sizes_pos K' A a)
    obtain ⟨-, E, hEm, hE2, hE⟩ := H3 (mm K' A R0) (μ a) (hμ a)
    refine ⟨E, hEm, hE2, fun ω hω => ?_⟩
    obtain ⟨σ, hσ, c, hc0, hcF, hPROP⟩ := hE ω hω
    refine ⟨σ, fun g => ?_, c, hc0, ?_, hPROP⟩
    · rw [← hσ g]; unfold outCell; rw [hagree a ha ω]
    · have hF := dis5_F_le K' A a ha (by omega) hk0
      have h1 : (c : ℝ) ≤ 3 * b := by
        calc (c : ℝ) ≤ _ := hcF
          _ ≤ b * 3 := by gcongr
          _ = 3 * b := by ring
      have h2 : (c : ℝ) ≤ cs := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
  choose E hEm hE2 hE using key
  -- pointwise count
  have hpt : ∀ ω, 3 * ((Finset.univ.filter (fun a : Fin (A + 1) => ω ∈ E a)).card) ≤ 2 * A + 1 := by
    intro ω
    by_cases hne : ∃ a0, ω ∈ E a0
    · obtain ⟨a0, ha0⟩ := hne
      obtain ⟨σ0, hσ0, -⟩ := hE a0 ω ha0
      have hsub : (Finset.univ.filter (fun a : Fin (A + 1) => ω ∈ E a)).map Fin.valEmbedding ⊆
          (Finset.range (A + 1)).filter (fun a => ∃ c : ℕ, 0 < c ∧ c ≤ cs ∧
            IsPROP c (rowsVal (sizes K' A a) (m := mm K' A R0) (ROW R0 v)) σ0) := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at hx
        obtain ⟨a, hωa, rfl⟩ := hx
        obtain ⟨σ, hσ, c, hc0, hcs', hP⟩ := hE a ω hωa
        have hσeq : σ = σ0 := by
          funext g
          apply Fin.ext
          have := (hσ g).symm.trans (hσ0 g)
          exact_mod_cast this
        subst hσeq
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨a.2, c, hc0, hcs', hP⟩
      have hcc := core_count K' A R0 cs v hR0 hcs (by omega) hv hrob σ0
      have := Finset.card_le_card hsub
      rw [Finset.card_map] at this
      omega
    · push Not at hne
      have : (Finset.univ.filter (fun a : Fin (A + 1) => ω ∈ E a)) = ∅ := by
        ext a; simp [hne a]
      rw [this]; simp
  -- integrate
  have := dis5_tape_prob
  have hsum : ∑ a : Fin (A + 1), PolySampIso.tape (E a) =
      ∫⁻ ω, ∑ a : Fin (A + 1), (E a).indicator 1 ω ∂PolySampIso.tape := by
    rw [MeasureTheory.lintegral_finsetSum _ (fun a _ =>
      (measurable_one.indicator (hEm a)))]
    congr 1; funext a
    rw [MeasureTheory.lintegral_indicator_one (hEm a)]
  have hpt' : ∀ ω, 3 * ∑ a : Fin (A + 1), (E a).indicator (1 : PolySampIso.Streams → ℝ≥0∞) ω ≤
      ((2 * A + 1 : ℕ) : ℝ≥0∞) := by
    intro ω
    have hs : ∑ a : Fin (A + 1), (E a).indicator (1 : PolySampIso.Streams → ℝ≥0∞) ω =
        ((Finset.univ.filter (fun a : Fin (A + 1) => ω ∈ E a)).card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      by_cases h : ω ∈ E a <;> simp [h]
    rw [hs]
    exact_mod_cast hpt ω
  have hupper : 3 * ∑ a : Fin (A + 1), PolySampIso.tape (E a) ≤ ((2 * A + 1 : ℕ) : ℝ≥0∞) := by
    rw [hsum, ← MeasureTheory.lintegral_const_mul' _ _ (by norm_num)]
    calc ∫⁻ ω, 3 * ∑ a : Fin (A + 1), (E a).indicator 1 ω ∂PolySampIso.tape
        ≤ ∫⁻ _ω, ((2 * A + 1 : ℕ) : ℝ≥0∞) ∂PolySampIso.tape := MeasureTheory.lintegral_mono hpt'
      _ = ((2 * A + 1 : ℕ) : ℝ≥0∞) := by simp
  have hlower : ((2 * A + 2 : ℕ) : ℝ≥0∞) ≤ 3 * ∑ a : Fin (A + 1), PolySampIso.tape (E a) := by
    calc ((2 * A + 2 : ℕ) : ℝ≥0∞) = 3 * ∑ _a : Fin (A + 1), (2 / 3 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← mul_assoc, mul_comm (3 : ℝ≥0∞), mul_assoc,
            ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
          push_cast; ring
      _ ≤ 3 * ∑ a : Fin (A + 1), PolySampIso.tape (E a) := by
          gcongr with a; exact hE2 a
  have := hlower.trans hupper
  have : (2 * A + 2 : ℕ) ≤ 2 * A + 1 := by exact_mod_cast this
  omega
