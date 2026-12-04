-- Prove2me | solution 1 for MinDegST.Red.reduction_prog_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T17:36:30.729144+00:00
-- url     : https://prove2.me/submissions/342ceac4-3bbd-4627-9bf6-f3754632518b

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram
import Theorems.hex_14.hex_6d.Thm_MinDegST_Reg_bfs_spec
import Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
import Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec
import Theorems.hex_93.hex_00.Thm_MinDegST_Red_rprocess_spec
import Theorems.hex_2b.hex_ee.Thm_MinDegST_Red_parse_spec
import Theorems.hex_c7.hex_46.Thm_MinDegST_Red_reduce_spec
import Theorems.hex_92.hex_79.Thm_MinDegST_Red_edges_spec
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

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_copy {d s : ℕ} (h : Q 1 (update σ d (σ s))) : Runs V (.copy d s) σ Q :=
  ⟨1, _, .copy d s σ, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

theorem r_ifle {x y : ℕ} {a b : Stmt}
    (ht : σ x ≤ σ y → Runs V a σ (fun k σ' => Q (k + 1) σ'))
    (hf : ¬ σ x ≤ σ y → Runs V b σ (fun k σ' => Q (k + 2) σ')) : Runs V (.ifle x y a b) σ Q := by
  by_cases h : σ x ≤ σ y
  · obtain ⟨k, σ', h1, h2⟩ := ht h
    exact ⟨k + 1, σ', .ifle_t _ _ _ _ _ _ _ h h1, h2⟩
  · obtain ⟨k, σ', h1, h2⟩ := hf h
    exact ⟨k + 2, σ', .ifle_f _ _ _ _ _ _ _ h h1, h2⟩

end rules

/-- **While rule with an indexed invariant**: `I p σ` says that the invariant holds with
remaining potential `p` (for potentials that are not a function of the registers). -/
theorem r_whileP {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : ℕ → Regs → Prop) (p0 : ℕ) (h0 : I p0 σ)
    (hstep : ∀ p σ, I p σ → σ x < σ y →
      Runs V body σ (fun k σ' => ∃ p', I p' σ' ∧ k + 2 + p' ≤ p))
    (hQ : ∀ k p σ', I p σ' → ¬ σ' x < σ' y → k + p ≤ p0 + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ p σ, I p σ → ∃ k σ' p', Exec V (.whilelt x y body) σ k σ' ∧
      I p' σ' ∧ ¬ σ' x < σ' y ∧ k + p' ≤ p + 1 := by
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro σ hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, p1, hI1, hk1⟩ := hstep p σ hI hc
        obtain ⟨k2, σ2, p2, h2, hI2, hc2, hk2⟩ := ih p1 (by omega) σ1 hI1
        exact ⟨k1 + k2 + 2, σ2, p2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, p, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', p', h1, h2, h3, h4⟩ := key p0 σ h0
  exact ⟨k, σ', h1, hQ k p' σ' h2 h3 h4⟩

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem exec_bounded {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    Bounded V σ → Bounded V σ' := by
  induction h with
  | skip σ => exact id
  | const d c σ hv => exact fun hb => bounded_update hb d hv
  | copy d s σ => exact fun hb => bounded_update hb d (hb s)
  | add d a b σ hv => exact fun hb => bounded_update hb d hv
  | sub d a b σ hv => exact fun hb => bounded_update hb d hv
  | mul d a b σ hv => exact fun hb => bounded_update hb d hv
  | div d a b σ hv => exact fun hb => bounded_update hb d hv
  | mod d a b σ hv => exact fun hb => bounded_update hb d hv
  | load d a σ => exact fun hb => bounded_update hb d (hb _)
  | store a s σ => exact fun hb => bounded_update hb _ (hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)
  | ifle_t x y s t σ σ' k _ _ ih => exact ih
  | ifle_f x y s t σ σ' k _ _ ih => exact ih
  | while_done x y body σ _ => exact id
  | while_step x y body σ σ₁ σ₂ k₁ k₂ _ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)

/-- Boundedness of the registers is preserved and may be added to any postcondition. -/
theorem r_bounded {s : Stmt} (hb : Bounded V σ) (h : Runs V s σ Q) :
    Runs V s σ (fun k σ' => Q k σ' ∧ Bounded V σ') := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, h2, exec_bounded h1 hb⟩

theorem r_addN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hV : x + y ≤ V)
    (h : Q 1 (update σ d ((x + y : ℕ) : ℤ))) : Runs V (.add d a b) σ Q := by
  have e : σ a + σ b = ((x + y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_add]
  exact r_add (by rw [e, Int.natAbs_natCast]; exact hV) (by rw [e]; exact h)

theorem r_subN {d a b : ℕ} (x y : ℕ) (ha : σ a = x) (hb : σ b = y) (hyx : y ≤ x) (hV : x ≤ V)
    (h : Q 1 (update σ d ((x - y : ℕ) : ℤ))) : Runs V (.sub d a b) σ Q := by
  have e : σ a - σ b = ((x - y : ℕ) : ℤ) := by rw [ha, hb, Nat.cast_sub hyx]
  refine r_sub ?_ (by rw [e]; exact h)
  rw [e, Int.natAbs_natCast]
  exact le_trans (Nat.sub_le _ _) hV

/-- Load from the (natural) address held in register `a`. -/
theorem r_loadN {d a : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ x = v)
    (h : Q 1 (update σ d v)) : Runs V (.load d a) σ Q := by
  refine r_load ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

/-- Store register `s` at the (natural) address held in register `a`. -/
theorem r_storeN {a s : ℕ} (x : ℕ) (v : ℤ) (ha : σ a = x) (hv : σ s = v)
    (h : Q 1 (update σ x v)) : Runs V (.store a s) σ Q := by
  refine r_store ?_
  rw [ha, Int.toNat_natCast, hv]
  exact h

end natRules

end MinDegST.RAM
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

theorem mem_cls {cov : Finset ℕ} {rep : ℕ → ℕ} {u v : ℕ} :
    u ∈ cls cov rep v ↔ u ∈ cov ∧ rep u = rep v := by simp [cls]

/-! ## The union-find state -/

section uf
variable {T cov : Finset ℕ} {pr up rep sz top : ℕ → ℕ}

/-- Cover the node `p` as a singleton class. -/
theorem UF.cover (h : UF T pr cov up rep sz top) {p : ℕ} (hp : p ∈ T) (hn : p ∉ cov) :
    UF T pr (insert p cov) (update up p p) (update rep p p) (update sz p 1) (update top p p) ∧
      cls (insert p cov) (update rep p p) p = {p} ∧
      (∀ v ∈ cov, cls (insert p cov) (update rep p p) v = cls cov rep v) ∧
      pot T (insert p cov) (update up p p) + 1 = pot T cov up := by
  have ne : ∀ v ∈ cov, v ≠ p := fun v hv e => hn (e ▸ hv)
  have hrep : ∀ v ∈ cov, rep v ≠ p := fun v hv => ne _ (h.rep_cov v hv)
  have c1 : cls (insert p cov) (update rep p p) p = {p} := by
    ext u
    rw [mem_cls, Finset.mem_insert, Finset.mem_singleton, update_self]
    constructor
    · rintro ⟨hu | hu, e⟩
      · exact hu
      · rw [update_of_ne (ne u hu)] at e
        exact absurd e (hrep u hu)
    · rintro rfl; exact ⟨Or.inl rfl, update_self ..⟩
  have c2 : ∀ v ∈ cov, cls (insert p cov) (update rep p p) v = cls cov rep v := by
    intro v hv
    ext u
    rw [mem_cls, mem_cls, Finset.mem_insert, update_of_ne (ne v hv)]
    constructor
    · rintro ⟨rfl | hu, e⟩
      · rw [update_self] at e
        exact absurd e.symm (hrep v hv)
      · rw [update_of_ne (ne u hu)] at e
        exact ⟨hu, e⟩
    · rintro ⟨hu, e⟩
      exact ⟨Or.inr hu, by rw [update_of_ne (ne u hu)]; exact e⟩
  have hup : ∀ v ∈ cov, update up p p v = up v := fun v hv => update_of_ne (ne v hv) ..
  refine ⟨?_, c1, c2, ?_⟩
  · constructor
    · exact Finset.insert_subset hp h.sub
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.mem_insert_self _ _
      · rw [update_of_ne (ne v hv)]; exact Finset.mem_insert_of_mem (h.rep_cov v hv)
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.mem_insert_self _ _
      · rw [hup v hv]; exact Finset.mem_insert_of_mem (h.up_cov v hv)
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]
      · rw [hup v hv, update_of_ne (ne _ (h.up_cov v hv)), update_of_ne (ne v hv)]
        exact h.rep_up v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; exact update_self ..
      · rw [hup v hv, update_of_ne (ne v hv)]; exact h.root v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self, update_self]
      · rw [update_of_ne (ne v hv), hup _ (h.rep_cov v hv)]; exact h.up_rep v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro e; exact absurd (update_self ..) e
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), update_of_ne (ne _ (h.up_cov v hv))]
        exact h.size_up v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]
      · rw [update_of_ne (ne v hv)]; exact h.sz_pos v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [update_self]; exact Finset.card_pos.2 ⟨v, hp⟩
      · rw [update_of_ne (ne v hv)]; exact h.sz_le v hv
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; rw [update_self, c1, Finset.card_singleton]
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.sz_root v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _; rw [update_self, c1]; exact Finset.mem_singleton_self _
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.top_mem v hv e
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · intro _ u hu hne
        rw [c1, Finset.mem_singleton] at hu
        rw [update_self] at hne
        exact absurd hu hne
      · rw [hup v hv]
        intro e
        rw [update_of_ne (ne v hv), c2 v hv]; exact h.top_par v hv e
  · unfold pot
    have e : (insert p cov).filter (fun v => update up p p v = v)
        = insert p (cov.filter fun v => up v = v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hv, e⟩
        · exact Or.inl rfl
        · rw [hup v hv] at e; exact Or.inr ⟨hv, e⟩
      · rintro (rfl | ⟨hv, e⟩)
        · exact ⟨Or.inl rfl, update_self ..⟩
        · exact ⟨Or.inr hv, by rw [hup v hv]; exact e⟩
    rw [e, Finset.card_insert_of_notMem (fun h' => hn (Finset.mem_filter.1 h').1),
      Finset.card_insert_of_notMem hn]
    have : (insert p cov).card ≤ T.card := Finset.card_le_card (Finset.insert_subset hp h.sub)
    rw [Finset.card_insert_of_notMem hn] at this
    omega

end uf

/-! ## Ancestors, and the parent of the deeper top -/

section anc
variable {T S : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}

end anc

/-! ## One merge step from the invariant of the merge loop -/

end MinDegST.Reg
end

section
/-! The union-find part of the program: `find`, `cover`, `union`, `merge`. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Memory layout -/

theorem Const.frame {n H0 k : ℕ} {σ σ' : Regs} (h : Const n H0 k σ)
    (e : ∀ a, a < 20 ∨ a = 24 → σ' a = σ a) : Const n H0 k σ' where
  r2 := by rw [e 2 (by omega)]; exact h.r2
  r3 := by rw [e 3 (by omega)]; exact h.r3
  r4 := by rw [e 4 (by omega)]; exact h.r4
  r5 := by rw [e 5 (by omega)]; exact h.r5
  r6 := by rw [e 6 (by omega)]; exact h.r6
  r7 := by rw [e 7 (by omega)]; exact h.r7
  r8 := by rw [e 8 (by omega)]; exact h.r8
  r9 := by rw [e 9 (by omega)]; exact h.r9
  r10 := by rw [e 10 (by omega)]; exact h.r10
  r11 := by rw [e 11 (by omega)]; exact h.r11
  r12 := by rw [e 12 (by omega)]; exact h.r12
  r13 := by rw [e 13 (by omega)]; exact h.r13
  r14 := by rw [e 14 (by omega)]; exact h.r14
  r15 := by rw [e 15 (by omega)]; exact h.r15
  r16 := by rw [e 16 (by omega)]; exact h.r16
  r17 := by rw [e 17 (by omega)]; exact h.r17
  r18 := by rw [e 18 (by omega)]; exact h.r18
  r19 := by rw [e 19 (by omega)]; exact h.r19
  r24 := by rw [e 24 (by omega)]; exact h.r24

theorem Inst.card_le {n H0 V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    (g : Inst n H0 V T r pr dep) : T.card ≤ n := by
  have : T ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (g.sub v hv)
  simpa using Finset.card_le_card this

theorem UMem.frame {n H0 : ℕ} {T : Finset ℕ} {pr dep : ℕ → ℕ} {σ σ' : Regs} {cov : Finset ℕ}
    {up sz top : ℕ → ℕ} {qc : List ℕ} (h : UMem n H0 T pr dep σ cov up sz top qc)
    (hT : ∀ v ∈ T, v < n) (hc : cov ⊆ T) (hl : qc.length ≤ n) (hH : 128 ≤ H0)
    (e41 : σ' 41 = σ 41)
    (e : ∀ a, H0 + 4 * n ≤ a → a < H0 + 11 * n → (a < H0 + 9 * n ∨ H0 + 10 * n ≤ a) →
      σ' a = σ a) : UMem n H0 T pr dep σ' cov up sz top qc where
  up_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.up_mem v hv
  sz_mem v hv := by
    have := hT v (hc hv)
    rw [e _ (by omega) (by omega) (by omega)]; exact h.sz_mem v hv
  top_mem v hv hr := by
    have := hT v (hc hv)
    rw [e _ (by omega) (by omega) (by omega)]; exact h.top_mem v hv hr
  par_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.par_mem v hv
  dep_mem v hv := by
    have := hT v hv
    rw [e _ (by omega) (by omega) (by omega)]; exact h.dep_mem v hv
  q_mem i hi := by
    rw [e _ (by omega) (by omega) (by omega)]; exact h.q_mem i hi
  tail := by rw [e41]; exact h.tail
  q_nodup := h.q_nodup
  q_set := h.q_set

theorem UMem.len_le {n H0 : ℕ} {T : Finset ℕ} {pr dep : ℕ → ℕ} {σ : Regs} {cov : Finset ℕ}
    {up sz top : ℕ → ℕ} {qc : List ℕ} (h : UMem n H0 T pr dep σ cov up sz top qc)
    (hc : cov ⊆ T) : qc.length ≤ T.card := by
  rw [← List.toFinset_card_of_nodup h.q_nodup]
  refine Finset.card_le_card (fun v hv => hc ?_)
  exact (h.q_set v).1 (List.mem_toFinset.1 hv)

/-! ## `find` -/

section findsec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

end findsec

/-! ## `cover` and `union` -/

section uops
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ} {σ : Regs}

theorem cover_spec (g : Inst n H0 V T r pr dep) (c : Const n H0 k σ)
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc)
    {p : ℕ} (hp : p ∈ T) (hn : p ∉ cov) (h61 : σ 61 = (p : ℤ)) :
    Runs V cover σ (fun t σ' => t = 10 ∧
      UMem n H0 T pr dep σ' (insert p cov) (update up p p) (update sz p 1) (update top p p)
        (qc ++ [p]) ∧
      UFrame n H0 T σ σ' ∧ (∀ a, a < 41 ∨ (42 ≤ a ∧ a < 62) ∨ (65 ≤ a ∧ a < 128) →
        σ' a = σ a)) := by
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hpn := g.sub p hp
  have hlen : qc.length < n := by
    have h1 : (qc ++ [p]).Nodup := by
      refine m.q_nodup.append (List.nodup_singleton _) ?_
      intro v hv hv'
      rw [List.mem_singleton] at hv'
      exact hn ((m.q_set p).1 (hv' ▸ hv))
    have h2 : (qc ++ [p]).toFinset ⊆ T := by
      intro v hv
      rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact u.sub ((m.q_set v).1 hv)
      · exact hp
    have := Finset.card_le_card h2
    rw [List.toFinset_card_of_nodup h1, List.length_append, List.length_singleton] at this
    omega
  have h11 := c.r11
  have h12 := c.r12
  have h13 := c.r13
  have h15 := c.r15
  have h3 := c.r3
  have h41 := m.tail
  unfold cover
  refine r_seq (r_addN (H0 + 6 * n) p h11 h61 (by omega) ?_)
  refine r_seq (r_addN p 1 (by simp (disch := omega) only [update_of_ne, h61])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 6 * n + p) ((p + 1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]) ?_)
  refine r_seq (r_addN (H0 + 7 * n) p (by simp (disch := omega) only [update_of_ne, h12])
    (by simp (disch := omega) only [update_of_ne, h61]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 7 * n + p) ((1 : ℕ) : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h3]) ?_)
  refine r_seq (r_addN (H0 + 8 * n) p (by simp (disch := omega) only [update_of_ne, h13])
    (by simp (disch := omega) only [update_of_ne, h61]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 8 * n + p) (p : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h61]) ?_)
  refine r_seq (r_addN (H0 + 10 * n) qc.length (by simp (disch := omega) only [update_of_ne, h15])
    (by simp (disch := omega) only [update_of_ne, h41]) (by omega) ?_)
  refine r_seq (r_storeN (H0 + 10 * n + qc.length) (p : ℤ)
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, h61]) ?_)
  refine r_addN qc.length 1 (by simp (disch := omega) only [update_of_ne, h41])
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) ?_
  have hcov : ∀ v ∈ cov, v ≠ p := fun v hv e => hn (e ▸ hv)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · constructor
    · intro v hv
      have := g.sub v hv
      by_cases e : v = p
      · subst e
        rw [if_pos (Finset.mem_insert_self _ _), update_self]
        simp (disch := omega) only [update_of_ne, update_self]
      · simp (disch := omega) only [update_of_ne, Finset.mem_insert]
        rw [m.up_mem v hv]
        simp [e]
    · intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp (disch := omega) only [update_of_ne, update_self]
      · have := g.sub v (u.sub hv)
        have := hcov v hv
        simp (disch := omega) only [update_of_ne]
        exact m.sz_mem v hv
    · intro v hv hr
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp (disch := omega) only [update_of_ne, update_self]
      · have := g.sub v (u.sub hv)
        have := hcov v hv
        rw [update_of_ne this] at hr
        simp (disch := omega) only [update_of_ne]
        exact m.top_mem v hv hr
    · intro v hv
      have := g.sub v hv
      simp (disch := omega) only [update_of_ne]
      exact m.par_mem v hv
    · intro v hv
      have := g.sub v hv
      simp (disch := omega) only [update_of_ne]
      exact m.dep_mem v hv
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases e : i = qc.length
      · subst e
        rw [List.getElem_append_right (le_refl _)]
        simp (disch := omega) only [update_of_ne, update_self]
        simp
      · have hi' : i < qc.length := by omega
        rw [List.getElem_append_left hi']
        simp (disch := omega) only [update_of_ne]
        exact m.q_mem i hi'
    · rw [update_self, List.length_append, List.length_singleton]
    · refine m.q_nodup.append (List.nodup_singleton _) ?_
      intro v hv hv'
      rw [List.mem_singleton] at hv'
      exact hn ((m.q_set p).1 (hv' ▸ hv))
    · intro v
      rw [List.mem_append, List.mem_singleton, Finset.mem_insert, m.q_set]
      exact or_comm
  · intro a h1 h2 h3
    have := h2 p hp
    simp (disch := omega) only [update_of_ne]
  · intro a ha
    simp (disch := omega) only [update_of_ne]

end uops

/-! ## `merge` -/

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

end msec

end MinDegST.Reg
end

section
/-! The region procedure on one molecule: breadth-first search, initial regions, the queue of
covered nodes, and the output of the regions. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Linked lists -/

theorem LList.mono {σ σ' : Regs} {lo hi hi' : ℕ} (hh : hi ≤ hi')
    (e : ∀ a, lo ≤ a → a < hi → σ' a = σ a) {p : ℤ} {l : List ℕ} (h : LList σ lo hi p l) :
    LList σ' lo hi' p l := by
  induction l generalizing p with
  | nil => exact h
  | cons w t ih =>
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := h
    refine ⟨a, h1, h2, by omega, by rw [e a h2 (by omega)]; exact h4, ?_⟩
    rw [e (a + 1) (by omega) (by omega)]
    exact ih h5

theorem Stat.frame {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (h : Stat n H0 k j lo hi T adj fl dF σ) (hT : ∀ v ∈ T, v < n)
    (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (er : ∀ a, a < 21 ∨ a = 24 → σ' a = σ a)
    (em : ∀ a, (H0 ≤ a ∧ a < H0 + 3 * n) ∨ lo ≤ a → σ' a = σ a) :
    Stat n H0 k j lo hi T adj fl dF σ' where
  cn := h.cn.frame (fun a ha => er a (by omega))
  r20 := by rw [er 20 (by omega)]; exact h.r20
  g v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.g v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  f v hv := by
    have := hT v hv
    rw [em _ (by omega)]
    exact (h.f v hv).mono le_rfl (fun a ha _ => em a (Or.inr ha))
  d v hv := by
    have := hT v hv
    rw [em _ (by omega)]; exact h.d v hv

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Breadth-first search -/

theorem BFrame.reg {n H0 : ℕ} {T : Finset ℕ} {σ σ' : Regs} (h : BFrame n H0 T σ σ')
    (hH : 128 ≤ H0) {a : ℕ} (ha : a < 31 ∨ (41 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega)

theorem BFrame.stat {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (h : BFrame n H0 T σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo) :
    Stat n H0 k j lo hi T adj fl dF σ' := by
  refine s.frame hT hH hlo (fun a ha => h.reg hH (by omega)) (fun a ha => ?_)
  refine h a (by omega) (fun v hv => ?_) (by omega)
  have := hT v hv
  omega

end
end MinDegST.Reg
end

section
/-! The rest of the region procedure on one molecule: initial regions, the queue of covered
nodes, the member lists and the output; and the statement about the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-- The singletons of the slack nodes. -/
theorem fam_id (cov : Finset ℕ) (rep : ℕ → ℕ) (h : ∀ v ∈ cov, rep v = v) :
    fam cov rep = cov.image fun v => {v} := by
  refine Finset.image_congr (fun v hv => ?_)
  ext u
  rw [mem_cls, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, e⟩
    rwa [h u hu, h v hv] at e
  · rintro rfl
    exact ⟨hv, rfl⟩

theorem UF.empty (T : Finset ℕ) (pr up rep sz top : ℕ → ℕ) : UF T pr ∅ up rep sz top := by
  constructor <;> simp

/-! ## The frame of the whole procedure -/

theorem CFrame.trans {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ₁ σ₂ : Regs}
    (h1 : CFrame n H0 T wp σ σ₁) (h2 : CFrame n H0 T wp σ₁ σ₂) : CFrame n H0 T wp σ σ₂ :=
  fun a w x y z => (h2 a w x y z).trans (h1 a w x y z)

theorem BFrame.core {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : BFrame n H0 T σ σ') (hH : 128 ≤ H0) : CFrame n H0 T wp σ σ' := by
  intro a h1 h2 h3 _
  refine h a (by omega) (fun v hv => ?_) (by omega)
  exact ⟨(h2 v hv).1, (h2 v hv).2.1, (h2 v hv).2.2.1⟩

theorem CFrame.reg {n H0 : ℕ} {T : Finset ℕ} {wp : ℕ} {σ σ' : Regs}
    (h : CFrame n H0 T wp σ σ') (hH : 128 ≤ H0) (hwp : 128 ≤ wp) {a : ℕ}
    (ha : a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ (90 ≤ a ∧ a < 128)) : σ' a = σ a :=
  h a (by omega) (fun v _ => by omega) (by omega) (by omega)

theorem CFrame.stat {n H0 k j lo hi : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {wp : ℕ} {σ σ' : Regs} (h : CFrame n H0 T wp σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hc : T.card ≤ n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (hwp : H0 + 13 * n ≤ wp) (hwp' : wp + 2 * T.card ≤ lo) :
    Stat n H0 k j lo hi T adj fl dF σ' := by
  refine s.frame hT hH hlo (fun a ha => h.reg hH (by omega) (by omega)) (fun a ha => ?_)
  refine h a (by omega) (fun v hv => ?_) (by omega) (by omega)
  have := hT v hv
  omega

/-! ## Initial regions -/

theorem initCov_spec (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ) {ql : List ℕ} (Q : QMem n H0 j pr dep T ql σ)
    (hql : ql.toFinset = T) (hup : ∀ v ∈ T, σ (H0 + 6 * n + v) = 0) :
    Runs V initCov σ (fun t σ' => t ≤ 25 * T.card + 5 ∧ (∀ wp, CFrame n H0 T wp σ σ') ∧
      (∀ a, (H0 + 3 * n ≤ a ∧ a < H0 + 6 * n) ∨ (H0 + 9 * n ≤ a ∧ a < H0 + 10 * n) ∨
        (H0 + 11 * n ≤ a ∧ a < H0 + 13 * n) ∨ a = 31 ∨ a = 22 ∨ a = 23 → σ' a = σ a) ∧
      ∃ cov up rep sz top qc, UF T pr cov up rep sz top ∧
        UMem n H0 T pr dep σ' cov up sz top qc ∧
        fam cov rep = init T (fun v => dF v ≤ k)) := by
  have g := M.inst
  have hH := g.base
  have hV := g.bound
  have hTn := g.card_le
  have hlo := M.lo_le
  have h3 := S.cn.r3
  have hlen : ql.length = T.card := by
    rw [← hql, List.toFinset_card_of_nodup Q.nodup]
  have hmemT : ∀ v, v ∈ ql ↔ v ∈ T := fun v => by rw [← hql, List.mem_toFinset]
  unfold initCov
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_const (by simp) ?_)
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = update (update σ 32 0) 41 0 := ⟨_, rfl⟩
  rw [← hσ1]
  have k1 : ∀ a, a ≠ 32 → a ≠ 41 → σ1 a = σ a := by
    intro a h1 h2
    rw [hσ1, update_of_ne h2, update_of_ne h1]
  refine r_whileP (fun p τ => (∀ a, (a < 32 ∨ (36 ≤ a ∧ a < 41) ∨ 71 ≤ a) →
        (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
        (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → τ a = σ a) ∧
      ∃ i cov up rep sz top qc, i ≤ ql.length ∧ τ 32 = (i : ℤ) ∧ UF T pr cov up rep sz top ∧
        UMem n H0 T pr dep τ cov up sz top qc ∧ (∀ v ∈ cov, rep v = v) ∧
        (∀ v, v ∈ cov ↔ v ∈ ql.take i ∧ dF v ≤ k) ∧ 20 * (ql.length - i) ≤ p)
    (20 * ql.length) ?_ ?_ ?_
  · refine ⟨fun a h1 _ _ => k1 a (by omega) (by omega), 0, ∅, id, id, id, id, [], by omega,
      by rw [hσ1]; simp, UF.empty .., ?_, by simp, by simp, by omega⟩
    constructor
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega), hup v hv]
      simp
    · simp
    · simp
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega)]
      exact Q.par v ((hmemT v).2 hv)
    · intro v hv
      have := g.sub v hv
      rw [k1 _ (by omega) (by omega)]
      exact Q.dp v ((hmemT v).2 hv)
    · simp
    · rw [hσ1, update_self]; simp
    · simp
    · simp
  · rintro p τ ⟨fτ, i, cov, up, rep, sz, top, qc, hi', h32, u, m, hrep, hcov, hp⟩ hlt
    have t31 : τ 31 = (ql.length : ℤ) := by
      rw [fτ 31 (by omega) (fun v _ => by omega) (by omega)]; exact Q.cnt
    have hilt : i < ql.length := by
      rw [h32, t31] at hlt; exact_mod_cast hlt
    obtain ⟨v, hv⟩ : ∃ v, v = ql[i]'hilt := ⟨_, rfl⟩
    have hvq : v ∈ ql := hv ▸ List.getElem_mem hilt
    have hvT := (hmemT v).1 hvq
    have hvn := g.sub v hvT
    have hin : i < n := by omega
    have creg : ∀ a, a < 32 → τ a = σ a := fun a ha =>
      fτ a (by omega) (fun v _ => by omega) (by omega)
    have t14 : τ 14 = ((H0 + 9 * n : ℕ) : ℤ) := by rw [creg 14 (by omega)]; exact S.cn.r14
    have t7 : τ 7 = ((H0 + 2 * n : ℕ) : ℤ) := by rw [creg 7 (by omega)]; exact S.cn.r7
    have t24 : τ 24 = (k : ℤ) := by rw [creg 24 (by omega)]; exact S.cn.r24
    have t3 : τ 3 = ((1 : ℕ) : ℤ) := by rw [creg 3 (by omega)]; exact h3
    have eq : τ (H0 + 9 * n + i) = (v : ℤ) := by
      rw [fτ _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega), Q.q i hilt, hv]
    have ed : τ (H0 + 2 * n + v) = (dF v : ℤ) := by
      rw [fτ _ (by omega) (fun w hw => by have := g.sub w hw; omega) (by omega)]
      exact S.d v hvT
    have hvtake : v ∉ ql.take i := by
      have h := Q.nodup
      rw [← List.take_append_drop i ql, List.nodup_append] at h
      intro hm
      refine h.2.2 v hm v ?_ rfl
      rw [List.drop_eq_getElem_cons hilt, ← hv]; exact List.mem_cons_self
    have htake : ql.take (i + 1) = ql.take i ++ [v] := by
      rw [List.take_succ_eq_append_getElem hilt, ← hv]
    have hvc : v ∉ cov := fun h => hvtake ((hcov v).1 h).1
    unfold initBody
    refine r_seq (r_addN (H0 + 9 * n) i t14 h32 (by omega) ?_)
    refine r_seq (r_loadN (H0 + 9 * n + i) (v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, eq]) ?_)
    refine r_seq (r_addN (H0 + 2 * n) v (by simp (disch := omega) only [update_of_ne, t7])
      (by simp (disch := omega) only [update_self]) (by omega) ?_)
    refine r_seq (r_loadN (H0 + 2 * n + v) (dF v : ℤ) (update_self ..)
      (by simp (disch := omega) only [update_of_ne, ed]) ?_)
    obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = update (update (update (update τ 34 ((H0 + 9 * n + i : ℕ) : ℤ))
        33 (v : ℤ)) 34 ((H0 + 2 * n + v : ℕ) : ℤ)) 35 (dF v : ℤ) := ⟨_, rfl⟩
    rw [← hτ1]
    have e1 : ∀ a, a < 33 ∨ 36 ≤ a → τ1 a = τ a := by
      intro a ha
      rw [hτ1]
      simp (disch := omega) only [update_of_ne]
    have q35 : τ1 35 = (dF v : ℤ) := by rw [hτ1, update_self]
    have q33 : τ1 33 = (v : ℤ) := by
      rw [hτ1]; simp (disch := omega) only [update_of_ne, update_self]
    have q24 : τ1 24 = (k : ℤ) := by rw [e1 24 (by omega)]; exact t24
    have m1 : UMem n H0 T pr dep τ1 cov up sz top qc :=
      m.frame g.sub u.sub (le_trans (m.len_le u.sub) hTn) hH (e1 41 (by omega))
        (fun a h1 _ _ => e1 a (by omega))
    have c1 : Const n H0 k τ1 := S.cn.frame (fun a ha => by
      rw [e1 a (by omega), creg a (by omega)])
    have hif : Runs V (.ifle 35 24 (.seq (.copy 61 33) cover) .skip) τ1 (fun t σ' => t ≤ 13 ∧
        (∀ a, (a < 32 ∨ (36 ≤ a ∧ a < 41) ∨ 71 ≤ a) →
          (∀ v ∈ T, a ≠ H0 + 6 * n + v ∧ a ≠ H0 + 7 * n + v ∧ a ≠ H0 + 8 * n + v) →
          (a < H0 + 10 * n ∨ H0 + 11 * n ≤ a) → σ' a = τ1 a) ∧ σ' 32 = τ1 32 ∧ σ' 3 = τ1 3 ∧
        ∃ cov' up' rep' sz' top' qc', UF T pr cov' up' rep' sz' top' ∧
          UMem n H0 T pr dep σ' cov' up' sz' top' qc' ∧ (∀ v ∈ cov', rep' v = v) ∧
          (∀ w, w ∈ cov' ↔ w ∈ ql.take (i + 1) ∧ dF w ≤ k)) := by
      refine r_ifle (fun hle => ?_) (fun hle => ?_)
      · have hd : dF v ≤ k := by
          rw [q35, q24] at hle; exact_mod_cast hle
        refine r_seq (r_copy ?_)
        rw [q33]
        have c2 : Const n H0 k (update τ1 61 (v : ℤ)) :=
          c1.frame (fun a ha => by simp (disch := omega) only [update_of_ne])
        have m2 : UMem n H0 T pr dep (update τ1 61 (v : ℤ)) cov up sz top qc :=
          m1.frame g.sub u.sub (le_trans (m1.len_le u.sub) hTn) hH
            (by simp (disch := omega) only [update_of_ne])
            (fun a h1 _ _ => by simp (disch := omega) only [update_of_ne])
        refine r_mono (cover_spec g c2 u m2 hvT hvc (update_self ..)) ?_
        rintro t σ' ⟨ht, m', f', k'⟩
        obtain ⟨u', _, _, _⟩ := u.cover hvT hvc
        refine ⟨by omega, ?_, ?_, ?_, _, _, _, _, _, _, u', m', ?_, ?_⟩
        · intro a h1 h2 h3'
          by_cases ha : a < 41 ∨ 71 ≤ a
          · rw [f' a ha h2 h3', update_of_ne (by omega)]
          · omega
        · rw [k' 32 (by omega), update_of_ne (by omega)]
        · rw [k' 3 (by omega), update_of_ne (by omega)]
        · intro w hw
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact update_self ..
          · rw [update_of_ne (fun (e : w = v) => hvc (e ▸ hw))]; exact hrep w hw
        · intro w
          rw [Finset.mem_insert, hcov, htake, List.mem_append, List.mem_singleton]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inr rfl, hd⟩
            · exact ⟨Or.inl h1, h2⟩
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl h1
      · have hd : ¬ dF v ≤ k := by
          rw [q35, q24] at hle; exact_mod_cast hle
        refine r_skip ⟨by omega, fun _ _ _ _ => rfl, rfl, rfl, cov, up, rep, sz, top, qc, u, m1,
          hrep, fun w => ?_⟩
        rw [hcov, htake, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact absurd (h1 ▸ h2) hd
    refine r_seq (r_mono hif ?_)
    rintro t σ' ⟨ht, f', e32', e3', cov', up', rep', sz', top', qc', u', m', hrep', hcov'⟩
    have s32 : σ' 32 = (i : ℤ) := by rw [e32', e1 32 (by omega)]; exact h32
    have s3 : σ' 3 = ((1 : ℕ) : ℤ) := by rw [e3', e1 3 (by omega)]; exact t3
    refine r_addN i 1 s32 s3 (by omega) ?_
    have m'' : UMem n H0 T pr dep (update σ' 32 ((i + 1 : ℕ) : ℤ)) cov' up' sz' top' qc' :=
      m'.frame g.sub u'.sub (le_trans (m'.len_le u'.sub) hTn) hH
        (by rw [update_of_ne (by omega)]) (fun a h1 _ _ => by rw [update_of_ne (by omega)])
    refine ⟨20 * (ql.length - (i + 1)), ⟨?_, i + 1, cov', up', rep', sz', top', qc', by omega,
      update_self .., u', m'', hrep', hcov', le_rfl⟩, by omega⟩
    intro a h1 h2 h3'
    rw [update_of_ne (by omega), f' a h1 h2 h3', e1 a (by omega)]
    exact fτ a h1 h2 h3'
  · rintro t p τ ⟨fτ, i, cov, up, rep, sz, top, qc, hi', h32, u, m, hrep, hcov, hp⟩ hnlt ht
    have t31 : τ 31 = (ql.length : ℤ) := by
      rw [fτ 31 (by omega) (fun v _ => by omega) (by omega)]; exact Q.cnt
    have hi : i = ql.length := by
      rw [h32, t31] at hnlt
      have : ¬ i < ql.length := by exact_mod_cast hnlt
      omega
    refine ⟨by omega, ?_, fun a ha => fτ a (by omega)
      (fun v hv => by have := g.sub v hv; omega) (by omega), cov, up, rep, sz, top, qc, u, m, ?_⟩
    · intro wp a h1 h2 h3 _
      refine fτ a (by omega) (fun v hv => ?_) (by omega)
      have := h2 v hv
      exact ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1⟩
    · rw [fam_id cov rep hrep]
      unfold init
      congr 1
      ext w
      rw [hcov, hi, List.take_length, Finset.mem_filter, hmemT]

/-! ## The queue of covered nodes -/

/-! ## Member lists -/

end
end MinDegST.Reg
end

section
/-! The output of the regions of one molecule, and the specification of the whole procedure. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem Seg.congr {σ σ' : Regs} {a : ℕ} {l : List ℕ} (h : Seg σ a l)
    (e : ∀ b, a ≤ b → b < a + l.length → σ' b = σ b) : Seg σ' a l := fun i hi => by
  rw [e _ (by omega) (by omega)]; exact h i hi

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

/-! ## Member lists -/

/-! ## Output -/

/-! ## The whole procedure -/

end
end MinDegST.Reg
end

section
/-! Building the adjacency lists from the input, and the final output block. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

/-! ## Adjacency lists of an edge list -/

theorem eadj_snoc (es : List (ℕ × ℕ)) (e : ℕ × ℕ) : eadj (es ++ [e]) = addEdge (eadj es) e := by
  simp [eadj]

theorem pairs_length (es : List (ℕ × ℕ)) : (pairs es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

/-! ## Pushing onto a list -/

theorem Heap.frame {n H0 free : ℕ} {g f : ℕ → List ℕ} {σ σ' : Regs} (h : Heap n H0 free g f σ)
    (e21 : σ' 21 = σ 21)
    (e : ∀ a, (H0 ≤ a ∧ a < H0 + 2 * n) ∨ (H0 + 15 * n + 8 ≤ a ∧ a < free) → σ' a = σ a) :
    Heap n H0 free g f σ' where
  r21 := by rw [e21]; exact h.r21
  lo := h.lo
  g v hv := by
    rw [e _ (by omega)]
    exact (h.g v hv).mono le_rfl (fun a h1 h2 => e a (by omega))
  f v hv := by
    rw [e _ (by omega)]
    exact (h.f v hv).mono le_rfl (fun a h1 h2 => e a (by omega))

/-! ## Reading edges -/

/-! ## Set-up and output -/

theorem setup_spec {V n B L : ℕ} {σ : Regs} (h0 : σ 0 = (L : ℤ)) (h1 : σ 1 = (B : ℤ))
    (hn : σ (B + 1) = (n : ℤ)) (hB : 128 ≤ B) (hV : B + L + 32 + 16 * n + 100 ≤ V)
    {H0 : ℕ} (hH0 : H0 = B + L + 32) :
    Runs V setup σ (fun t σ' => t ≤ 40 ∧ (∀ k : ℕ, ∀ τ : Regs, τ 24 = (k : ℤ) → (∀ a, a < 20 → τ a = σ' a) → Const n H0 k τ) ∧
      σ' 21 = ((H0 + 15 * n + 8 : ℕ) : ℤ) ∧ σ' 22 = ((H0 + 13 * n + 2 : ℕ) : ℤ) ∧
      σ' 23 = ((0 : ℕ) : ℤ) ∧ σ' 1 = (B : ℤ) ∧ (∀ a, 26 ≤ a → σ' a = σ a)) := by
  unfold setup
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_const (by simp) ?_)
  refine r_seq (r_addN B 1 (by simp (disch := omega) only [update_of_ne, h1])
    (by simp (disch := omega) only [update_of_ne, update_self]; simp) (by omega) ?_)
  refine r_seq (r_loadN (B + 1) (n : ℤ) (update_self ..)
    (by simp (disch := omega) only [update_of_ne, hn]) ?_)
  refine r_seq (r_addN B L (by simp (disch := omega) only [update_of_ne, h1])
    (by simp (disch := omega) only [update_of_ne, h0]) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (B + L) 32 (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]; simp) (by omega) ?_)
  rw [← hH0]
  refine r_seq (r_copy ?_)
  simp only [update_self]
  refine r_seq (r_addN H0 n (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n) n (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n + n) n
    (by simp (disch := omega) only [update_self])
    (by simp (disch := omega) only [update_of_ne, update_self]) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n + n + n) 8
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]; simp) (by omega) ?_)
  refine r_seq (r_const (by simp; omega) ?_)
  refine r_seq (r_addN (H0 + n + n + n + n + n + n + n + n + n + n + n + n + n) 2
    (by simp (disch := omega) only [update_of_ne, update_self])
    (by simp (disch := omega) only [update_self]; simp) (by omega) ?_)
  refine r_const (by simp) ?_
  refine ⟨by omega, fun k τ hk e => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    all_goals first
      | exact hk
      | (rw [e _ (by omega)]
         simp (disch := omega) only [update_of_ne, update_self]
         try first
          | rfl
          | (congr 1 <;> omega)
          | simp)
  · simp (disch := omega) only [update_of_ne, update_self]
    congr 1; omega
  · simp (disch := omega) only [update_of_ne, update_self]
    congr 1; omega
  · simp (disch := omega) only [update_self]; simp
  · simp (disch := omega) only [update_of_ne, h1]
  · intro a ha
    simp (disch := omega) only [update_of_ne]

end MinDegST.Reg
end

section
/-! Specification of the program for one molecule given by its local data. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem sum_eadj_le (es : List (ℕ × ℕ)) (T : Finset ℕ) :
    ∑ v ∈ T, (eadj es v).length ≤ 2 * es.length := by
  induction es using List.reverseRecOn with
  | nil => simp [eadj]
  | append_singleton es e ih =>
    have step : ∀ (g : ℕ → List ℕ) (x w : ℕ),
        ∑ v ∈ T, (add1 g x w v).length ≤ (∑ v ∈ T, (g v).length) + 1 := by
      intro g x w
      have : ∀ v ∈ T, (add1 g x w v).length = (g v).length + (if v = x then 1 else 0) := by
        intro v _
        by_cases h : v = x
        · subst h; simp [add1]
        · simp [add1, h]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
      split_ifs <;> omega
    rw [eadj_snoc, List.length_append, List.length_singleton]
    unfold addEdge
    have h1 := step (add1 (eadj es) e.1 e.2) e.2 e.1
    have h2 := step (eadj es) e.1 e.2
    omega

/-! ## The input -/

section
variable {V n H0 B Len : ℕ}

/-! ## Node records -/

/-! ## The forest edges -/

/-! ## All node records -/

/-! ## Parsing -/

end

/-! ## The program for one molecule -/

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
/-! The merge along an edge, recording for each newly covered node the edge and a neighbour of the
node on the path. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

section msec
variable {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}

end msec

end MinDegST.Red
end

section
/-! The scan of the queue of covered nodes with the recording merge. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem RPFrame.refl (n H0 W : ℕ) (T : Finset ℕ) (σ : Regs) : RPFrame n H0 W T σ σ :=
  fun _ _ _ _ _ _ => rfl

theorem RPFrame.stat {n H0 k j lo hi W : ℕ} {T : Finset ℕ} {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ}
    {σ σ' : Regs} (f : RPFrame n H0 W T σ σ') (s : Stat n H0 k j lo hi T adj fl dF σ)
    (hT : ∀ v ∈ T, v < n) (hH : 128 ≤ H0) (hlo : H0 + 15 * n + 8 ≤ lo)
    (hW : H0 + 15 * n + 8 ≤ W) (hiW : hi ≤ W) : Stat n H0 k j lo hi T adj fl dF σ' := by
  have er : ∀ a, a < 41 → σ' a = σ a := fun a ha =>
    f a (by omega) (by omega) (fun v _ => by omega) (by omega) (by omega)
  have eh : ∀ a, H0 ≤ a → a < H0 + 3 * n → σ' a = σ a := fun a h1 h2 =>
    f a (by omega) (by omega) (fun v hv => by have := hT v hv; omega) (by omega) (by omega)
  have em : ∀ a, lo ≤ a → a < hi → σ' a = σ a := fun a h1 h2 =>
    f a (by omega) (by omega) (fun v hv => by have := hT v hv; omega) (by omega) (by omega)
  refine
    { cn := s.cn.frame (fun a ha => er a (by omega))
      r20 := by rw [er 20 (by omega)]; exact s.r20
      g := fun v hv => ?_
      f := fun v hv => ?_
      d := fun v hv => ?_ }
  · have := hT v hv
    rw [eh _ (by omega) (by omega)]
    exact (s.g v hv).mono le_rfl em
  · have := hT v hv
    rw [eh _ (by omega) (by omega)]
    exact (s.f v hv).mono le_rfl em
  · have := hT v hv
    rw [eh _ (by omega) (by omega)]; exact s.d v hv

section
variable {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
variable {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}

end

end MinDegST.Red
end

section
/-! Specification of the program for the whole graph and a list of molecules. -/

set_option autoImplicit false

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem mem_eadj (es : List (ℕ × ℕ)) (v w : ℕ) : w ∈ eadj es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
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
    rw [eadj_snoc]
    unfold addEdge
    rw [step, step, ih]
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    tauto

/-! ## The input -/

section
variable {V n H0 B Len : ℕ}

/-! ## Reading the two edge lists -/

end

/-! ## The molecule loop -/

section
variable {V n H0 B Len k free N off : ℕ} {es fs : List (ℕ × ℕ)} {ms : List (ℕ × ℕ × ℕ)}
variable {T : ℕ → Finset ℕ} {pr dep : ℕ → ℕ → ℕ} {path : ℕ → ℕ → ℕ → Finset ℕ}

end

/-! ## The whole program -/

end MinDegST.Reg
end

section
/-! The edge loops do not write above the heap. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

end MinDegST.Red
end

section
/-! Parsing the input of Lemma 14.4. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

variable {V n H0 B Len : ℕ}

theorem vals_length (dF : ℕ → ℕ) (vs : List ℕ) :
    (vs.flatMap fun v => [v, dF v]).length = 2 * vs.length := by
  induction vs with
  | nil => rfl
  | cons a t ih => simp [ih]; omega

theorem input4_length (k u : ℕ) (vs : List ℕ) (dF : ℕ → ℕ) (gs fs : List (ℕ × ℕ)) :
    (input4 n k u vs dF gs fs).length = 6 + 2 * vs.length + 2 * gs.length + 2 * fs.length := by
  simp only [input4, List.length_append, List.length_cons, List.length_nil, vals_length,
    pairs_length]
  omega

end MinDegST.Red
end

section
/-! The reduction work list and the output of the kept forest edges. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem pairs_adds_le (slk : ℕ → Prop) [DecidablePred slk] (X Y : ℕ → ℕ) (D : List ℕ) :
    (pairs (adds slk X Y D)).length ≤ 2 * D.length := by
  rw [pairs_length, adds, List.length_map]
  exact Nat.mul_le_mul_left 2 (List.length_filter_le _ _)

section
variable {n H0 V W k u : ℕ} {X Y A dF : ℕ → ℕ}

end

/-! ## The kept forest edges -/

/-! ## The length cell -/

theorem fin_spec {V O w : ℕ} {σ : Regs} (h3 : σ 3 = ((1 : ℕ) : ℤ)) (h22 : σ 22 = (w : ℤ))
    (h106 : σ 106 = (O : ℤ)) (hO : 128 ≤ O) (hw : O + 1 ≤ w) (hV : w ≤ V) :
    Runs V fin σ (fun t σ' => t = 4 ∧ σ' 1 = (O : ℤ) ∧ σ' O = ((w - O - 1 : ℕ) : ℤ) ∧
      ∀ a, a ≠ 1 → a ≠ 123 → a ≠ O → σ' a = σ a) := by
  unfold fin
  refine r_seq (r_subN w O h22 h106 (by omega) hV ?_)
  refine r_seq (r_subN (w - O) 1 (update_self ..)
    (by simp (disch := omega) only [update_of_ne, h3]) (by omega) (by omega) ?_)
  refine r_seq (r_storeN O ((w - O - 1 : ℕ) : ℤ) (by simp (disch := omega) only [update_of_ne, h106])
    (update_self ..) ?_)
  refine r_copy ?_
  refine ⟨rfl, ?_, ?_, fun a a1 a2 a3 => ?_⟩
  · simp (disch := omega) only [update_of_ne, update_self, h106]
  · simp (disch := omega) only [update_of_ne, update_self]
  · simp only [update_of_ne a1, update_of_ne a2, update_of_ne a3]

end MinDegST.Red
end

section
/-! The specification of the program of Lemma 14.4. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem chk_reduction_prog_spec {V n k u r : ℕ} {vs : List ℕ} {pr dep dF : ℕ → ℕ} {gs fs : List (ℕ × ℕ)}
    {path : ℕ → ℕ → Finset ℕ} (h : Loc n k u r vs pr dep dF gs fs path) (I : List ℕ)
    (hI : I = input4 n k u vs dF gs fs) (σ : Regs) (h0 : σ 0 = (I.length : ℤ)) (hseg : Seg σ 1 I)
    (hzero : ∀ a, I.length < a → σ a = 0) (hb : Bounded V σ)
    (hV : 200 * (n + I.length) + 2000 ≤ V) :
    Runs V prog σ (fun t σ' =>
      t ≤ 20000 * (Nat.size n + 2) * (vs.length - 1 + gs.length + fs.length) +
        20000 * (vs.length + gs.length + fs.length + 1) ∧
      ∃ (X Y A : ℕ → ℕ) (Q : Finset (Finset ℕ)),
        Hist (eadj gs) path pr (init vs.toFinset (fun v => dF v ≤ k)) X Y A Q ∧
        Outcome (eadj gs) path (init vs.toFinset (fun v => dF v ≤ k)) Q ∧
        ∀ Z, RTree (fun v => dF v ≤ k) X Y u Z → ∀ (_ : Z.Nodup), ∃ D : List ℕ, D.Perm Z ∧
          ∀ out, out = pairs (adds (fun v => dF v ≤ k) X Y D) ++
              pairs (kept (mark (fun v => dF v ≤ k) A D) fs) →
            σ' 0 = (out.length : ℤ) ∧ Seg σ' 1 out) := by
  obtain ⟨tl, hr⟩ := h.head
  obtain ⟨Len, hLen⟩ : ∃ Len, Len = I.length := ⟨_, rfl⟩
  have hIlen : Len = 6 + 2 * vs.length + 2 * gs.length + 2 * fs.length := by
    rw [hLen, hI, input4_length]
  have hkn := h.k_le
  have hn : σ 1 = (n : ℤ) := by
    have := hseg 0 (by omega)
    simpa [hI, input4] using this
  have hk : σ 2 = (k : ℤ) := by
    have := hseg 1 (by omega)
    simpa [hI, input4] using this
  unfold prog
  refine r_seq (relocate_spec σ Len k (by omega) (hLen ▸ h0) hk hb (by omega) _ ?_)
  intro t1 σ1 B ht1 hBdef c0 c1 ccopy czero hb1
  obtain ⟨H0, hH0⟩ : ∃ H0, H0 = B + Len + 32 := ⟨_, rfl⟩
  have hB : 128 ≤ B := by omega
  have hH : 128 ≤ H0 := by omega
  have hbound : H0 + 16 * n + 2 * Len + 100 ≤ V := by omega
  obtain ⟨W, hW⟩ : ∃ W, W = H0 + 15 * n + 8 + 4 * gs.length + 4 * fs.length := ⟨_, rfl⟩
  have hWlo : H0 + 15 * n + 8 ≤ W := by omega
  have hWV : W + 8 * n + Len + 100 ≤ V := by omega
  have hseg1 : Seg σ1 (B + 1) I := by
    intro i hi
    have e := ccopy (i + 1) (Or.inl (by omega))
    rw [show B + 1 + i = B + (i + 1) by omega, e, Nat.add_comm i 1]
    exact hseg i hi
  have hz : ∀ a, H0 ≤ a → σ1 a = 0 := fun a ha =>
    czero a (by omega) (hzero a (by omega))
  have e1n : σ1 (B + 1) = (n : ℤ) := by
    have e := ccopy 1 (Or.inl (by omega))
    rw [e]; exact hn
  have hmemT : ∀ v, v ∈ vs.toFinset ↔ v ∈ vs := fun v => List.mem_toFinset
  have hT : ∀ v ∈ vs.toFinset, v < n := fun v hv => h.lt v ((hmemT v).1 hv)
  have hTcard : vs.toFinset.card = vs.length := List.toFinset_card_of_nodup h.nodup
  have hTn : vs.length ≤ n := by
    have : vs.toFinset ⊆ Finset.range n := fun v hv => Finset.mem_range.2 (hT v hv)
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    omega
  have hgsn : ∀ e ∈ gs, e.1 < n ∧ e.2 < n := fun e he =>
    ⟨h.lt _ (h.gs_mem e he).1, h.lt _ (h.gs_mem e he).2⟩
  have hfsn : ∀ e ∈ fs, e.1 < n ∧ e.2 < n := fun e he =>
    ⟨h.lt _ (h.fs_mem e he).1, h.lt _ (h.fs_mem e he).2⟩
  have hadjT : ∀ x, ∀ y ∈ eadj gs x, y ∈ vs.toFinset := by
    intro x y hy
    rw [hmemT]
    rcases (mem_eadj gs x y).1 hy with e | e
    · exact (h.gs_mem _ e).2
    · exact (h.gs_mem _ e).1
  have main : Runs V main σ1 (fun t σ' =>
      t ≤ 10 * vs.length + 24 * gs.length + 24 * fs.length + 170 +
          (∑ v ∈ vs.toFinset, (25 * (eadj fs v).length + 20)) + 25 * vs.length +
          (if vs.length ≤ 1 then 0 else
            (∑ v ∈ vs.toFinset, pw n (eadj gs) v) + 2 * vs.length * mc n) +
          32 * vs.length + 30 * fs.length ∧
      ∃ (X Y A : ℕ → ℕ) (Q : Finset (Finset ℕ)),
        Hist (eadj gs) path pr (init vs.toFinset (fun v => dF v ≤ k)) X Y A Q ∧
        Outcome (eadj gs) path (init vs.toFinset (fun v => dF v ≤ k)) Q ∧
        ∀ Z, RTree (fun v => dF v ≤ k) X Y u Z → ∀ (_ : Z.Nodup), ∃ D : List ℕ, D.Perm Z ∧
          ∀ out, out = pairs (adds (fun v => dF v ≤ k) X Y D) ++
              pairs (kept (mark (fun v => dF v ≤ k) A D) fs) →
            σ' 1 = ((W + 5 * n : ℕ) : ℤ) ∧ σ' (W + 5 * n) = (out.length : ℤ) ∧
            Seg σ' (W + 5 * n + 1) out ∧ out.length ≤ 2 * vs.length + 2 * fs.length) := by
    unfold MinDegST.Red.main
    refine r_seq (r_mono (setup_spec (n := n) c0 c1 e1n hB (by omega) hH0) ?_)
    rintro t2 σ2 ⟨ht2, hcn, h21, _, _, h2_1, k2⟩
    have mem2 : ∀ a, 26 ≤ a → σ2 a = σ1 a := k2
    have hC := hcn 0 (update σ2 24 0) (by rw [update_self]; simp)
      (fun a ha => update_of_ne (by omega) ..)
    have creg : ∀ a, a < 20 → (update σ2 24 0) a = σ2 a :=
      fun a ha => update_of_ne (by omega) ..
    have lay2 : Lay V n H0 B Len I σ2 := by
      refine ⟨hB, hH0, hbound, hLen.symm, hseg1.congr (fun b h1 h2 => mem2 b (by omega)),
        ?_, ?_, ?_, ?_⟩
      · rw [← creg 3 (by omega)]; exact hC.r3
      · rw [← creg 5 (by omega)]; exact hC.r5
      · rw [← creg 6 (by omega)]; exact hC.r6
      · rw [← creg 7 (by omega)]; exact hC.r7
    have heap2 : Heap n H0 (H0 + 15 * n + 8) (fun _ => []) (fun _ => []) σ2 := by
      refine ⟨h21, le_rfl, fun v hv => ?_, fun v hv => ?_⟩
      · show σ2 (H0 + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
      · show σ2 (H0 + n + v) = 0
        rw [mem2 _ (by omega)]; exact hz _ (by omega)
    refine r_seq (r_mono (parse_spec lay2 hI hr h.lt hgsn hfsn h2_1 heap2) ?_)
    rintro t3 σ3 ⟨ht3, k3, heap3, hd3, h324, h325, h3110, h3112, h3111, hhi3⟩
    rw [← hW] at heap3
    have kreg : ∀ a, a < 20 → σ3 a = σ2 a := fun a ha =>
      k3 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have mem3 : ∀ a, W ≤ a → σ3 a = σ3 a := fun _ _ => rfl
    have cn3 : Const n H0 k σ3 := hcn k σ3 h324 kreg
    -- memory above the heap is still zero
    have zero3 : ∀ a, H0 + 3 * n ≤ a → a < H0 + 15 * n + 8 → σ3 a = 0 := by
      intro a a1 a2
      rw [k3 a (by omega) (by omega) (by omega) (by omega) (by omega) a2, mem2 a (by omega)]
      exact hz a (by omega)
    have h3r := cn3.r3
    have h2r : σ3 2 = (n : ℤ) := cn3.r2
    have h21' := heap3.r21
    unfold alloc
    refine r_seq ?_
    refine r_seq (r_copy ?_)
    rw [h21']
    refine r_seq (r_addN W n (update_self ..) (by simp (disch := omega) only [update_of_ne, h2r])
      (by omega) ?_)
    refine r_seq (r_addN (W + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_addN (W + n + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_addN (W + n + n + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_addN (W + n + n + n + n) n (update_self ..)
      (by simp (disch := omega) only [update_of_ne, h2r]) (by omega) ?_)
    refine r_seq (r_const (by simp) ?_)
    refine r_const (by simp; omega) ?_
    obtain ⟨σ4, hσ4⟩ : ∃ σ4 : Regs, σ4 = update (update (update (update (update (update (update
        (update σ3 100 (W : ℤ)) 101 ((W + n : ℕ) : ℤ)) 102 ((W + n + n : ℕ) : ℤ)) 104
        ((W + n + n + n : ℕ) : ℤ)) 105 ((W + n + n + n + n : ℕ) : ℤ)) 106
        ((W + n + n + n + n + n : ℕ) : ℤ)) 26 0) 20 1 := ⟨_, rfl⟩
    rw [← hσ4]
    have k4 : ∀ a, a ≠ 20 → a ≠ 26 → (a < 100 ∨ 107 ≤ a) → σ4 a = σ3 a := by
      intro a a1 a2 a3
      have b : a ≠ 100 ∧ a ≠ 101 ∧ a ≠ 102 ∧ a ≠ 104 ∧ a ≠ 105 ∧ a ≠ 106 := by
        clear * - a3
        omega
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
      rw [hσ4]
      simp only [update_of_ne a1, update_of_ne a2, update_of_ne b1, update_of_ne b2,
        update_of_ne b3, update_of_ne b4, update_of_ne b5, update_of_ne b6]
    have r100 : σ4 100 = (W : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]
    have r101 : σ4 101 = ((W + n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]
    have r102 : σ4 102 = ((W + 2 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have r104 : σ4 104 = ((W + 3 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have r105 : σ4 105 = ((W + 4 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have r106 : σ4 106 = ((W + 5 * n : ℕ) : ℤ) := by
      rw [hσ4]; simp (disch := omega) only [update_of_ne, update_self]; congr 1; omega
    have cn4 : Const n H0 k σ4 :=
      cn3.frame (fun a ha => k4 a (by omega) (by omega) (by omega))
    have rv : r ∈ vs := by rw [hr]; simp
    have M : Mol n H0 V k 1 (H0 + 15 * n + 8) W vs.toFinset r pr dep (eadj gs) (eadj fs) dF
        path := by
      refine ⟨⟨hH, by omega, hT, h.tree, fun v hv => h.pr_le v ((hmemT v).1 hv),
        fun v hv => h.dep_le v ((hmemT v).1 hv)⟩, h.pfun, le_rfl, by omega, by omega, by omega,
        fun v hv => ?_, fun v hv w hw => ?_, fun v hv w hw ha => ?_,
        fun v hv => h.fl_nodup v ((hmemT v).1 hv), fun v hv w => ?_, fun v hv w hw => ?_⟩
      · have := h.dF_le v ((hmemT v).1 hv); omega
      · exact hT w (hadjT v w hw)
      · rw [mem_eadj] at ha ⊢
        exact ha.symm
      · rw [h.fl_mem v ((hmemT v).1 hv), hmemT]
      · rcases (h.fl_mem v ((hmemT v).1 hv) w).1 hw with ⟨hwv, _⟩ | e
        · exact h.lt w hwv
        · have := h.pr_le v ((hmemT v).1 hv); omega
    have heap4 : Heap n H0 W (eadj gs) (eadj fs) σ4 := by
      refine heap3.frame (k4 21 (by omega) (by omega) (by omega)) (fun a ha => ?_)
      have b : a ≠ 20 ∧ a ≠ 26 ∧ (a < 100 ∨ 107 ≤ a) := by
        clear * - ha hH
        omega
      exact k4 a b.1 b.2.1 b.2.2
    have S : Stat n H0 k 1 (H0 + 15 * n + 8) W vs.toFinset (eadj gs) (eadj fs) dF σ4 := by
      refine ⟨cn4, by rw [hσ4, update_self]; simp, fun v hv => heap4.g v (hT v hv),
        fun v hv => heap4.f v (hT v hv), fun v hv => ?_⟩
      have := hT v hv
      rw [k4 _ (by omega) (by omega) (by omega)]
      exact hd3 v ((hmemT v).1 hv)
    have q25 : σ4 25 = (r : ℤ) := by rw [k4 25 (by omega) (by omega) (by omega)]; exact h325
    have q26 : σ4 26 = (pr r : ℤ) := by
      rw [h.pr_root, hσ4, update_of_ne (by omega), update_self]; simp
    have zero4 : ∀ a, H0 + 3 * n ≤ a → a < H0 + 15 * n + 8 → σ4 a = 0 := by
      intro a a1 a2
      rw [k4 a (by omega) (by omega) (by omega)]
      exact zero3 a a1 a2
    have zeroW : ∀ a, W ≤ a → σ4 a = 0 := by
      intro a a1
      have b : a ≠ 20 ∧ a ≠ 26 ∧ (a < 100 ∨ 107 ≤ a) ∧ H0 + 15 * n + 8 ≤ a := by
        clear * - a1 hH hWlo
        omega
      rw [k4 a b.1 b.2.1 b.2.2.1, hhi3 a (by omega), mem2 a (by omega)]
      exact hz a (by omega)
    -- search
    refine r_seq (r_mono (bfs_spec M S q25 q26) ?_)
    rintro t5 σ5 ⟨ht5, f5, ql, Q5, hql⟩
    have S5 : Stat n H0 k 1 (H0 + 15 * n + 8) W vs.toFinset (eadj gs) (eadj fs) dF σ5 :=
      f5.stat S hT (le_trans (le_of_eq hTcard) hTn |> fun _ => hH) (by omega)
    have hup5 : ∀ v ∈ vs.toFinset, σ5 (H0 + 6 * n + v) = 0 := by
      intro v hv
      have := hT v hv
      rw [f5 _ (by omega) (fun w hw => by have := hT w hw; omega) (by omega)]
      exact zero4 _ (by omega) (by omega)
    -- initial regions
    refine r_seq (r_mono (initCov_spec M S5 Q5 hql hup5) ?_)
    rintro t6 σ6 ⟨ht6, f6, g6, cov, up, rep, sz, top, qc, uf, um, hfam⟩
    have f46 : CFrame n H0 vs.toFinset (H0 + 13 * n) σ4 σ6 := (f5.core hH).trans (f6 _)
    have S6 : Stat n H0 k 1 (H0 + 15 * n + 8) W vs.toFinset (eadj gs) (eadj fs) dF σ6 := by
      refine f46.stat S hT (le_trans (le_of_eq rfl) (by omega)) hH (by omega) (by omega)
        (by omega)
    have hcl := Finset.card_le_card (show vs.toFinset ⊆ vs.toFinset from le_rfl)
    have hi6 : ∀ a, (a < 22 ∨ (90 ≤ a ∧ a < 128) ∨ W ≤ a) → σ6 a = σ4 a := by
      intro a ha
      have b : (a < 22 ∨ (24 ≤ a ∧ a < 27) ∨ 90 ≤ a) := by
        clear * - ha hWlo hH
        omega
      refine f46 a b (fun v hv => ?_) ?_ ?_
      · have := hT v hv
        clear * - ha hWlo hH this
        omega
      · clear * - ha hWlo hH
        omega
      · have : vs.toFinset.card ≤ n := by omega
        clear * - ha hWlo hH this
        omega
    have wr6 : WReg n H0 V W σ6 := by
      refine ⟨hWlo, by omega, ?_, ?_, ?_⟩
      · rw [hi6 100 (by omega)]; exact r100
      · rw [hi6 101 (by omega)]; exact r101
      · rw [hi6 102 (by omega)]; exact r102
    have zero6 : ∀ a, W ≤ a → σ6 a = 0 := fun a ha => by
      rw [hi6 a (Or.inr (Or.inr ha))]; exact zeroW a ha
    have P0 : PState n H0 vs.toFinset pr dep (eadj gs) path
        (init vs.toFinset (fun v => dF v ≤ k)) σ6 cov up rep sz top qc :=
      ⟨uf, um, hfam ▸ .refl⟩
    have hist0 : HistM (eadj gs) path pr (init vs.toFinset (fun v => dF v ≤ k)) n W σ6 cov rep :=
      ⟨hfam ▸ .init, fun a ha _ => by rw [zero6 a ha]⟩
    -- the region procedure
    have stamp : ∀ v < n, (σ6 (H0 + 3 * n + v) = ((1 : ℕ) : ℤ) ↔ v ∈ vs.toFinset) := by
      intro v hv
      have f56 : σ6 (H0 + 3 * n + v) = σ5 (H0 + 3 * n + v) :=
        g6 _ (Or.inl ⟨by omega, by omega⟩)
      constructor
      · intro e
        by_contra hvT
        have e0 : σ5 (H0 + 3 * n + v) = 0 := by
          rw [f5 _ (by omega) (fun w hw => ?_) (by omega)]
          · exact zero4 _ (by omega) (by omega)
          · have := hT w hw
            have : v ≠ w := fun e => hvT (e ▸ hw)
            omega
        rw [f56, e0] at e
        exact absurd e (by simp)
      · intro hvT
        rw [f56]
        exact Q5.st v (List.mem_toFinset.1 (hql.symm ▸ hvT))
    have guard : Runs V (.ifle 31 20 .skip rprocess) σ6 (fun t σ' =>
        t ≤ (if vs.length ≤ 1 then 1 else
          (∑ v ∈ vs.toFinset, pw n (eadj gs) v) + 2 * vs.length * mc n + 7) ∧
        RPFrame n H0 W vs.toFinset σ6 σ' ∧ ∃ cov up rep sz top qc,
        PState n H0 vs.toFinset pr dep (eadj gs) path (init vs.toFinset (fun v => dF v ≤ k)) σ'
          cov up rep sz top qc ∧
        Outcome (eadj gs) path (init vs.toFinset (fun v => dF v ≤ k)) (fam cov rep) ∧
        HistM (eadj gs) path pr (init vs.toFinset (fun v => dF v ≤ k)) n W σ' cov rep) := by
      have h31 : σ6 31 = (vs.length : ℤ) := by
        rw [g6 31 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Q5.cnt,
          ← List.toFinset_card_of_nodup Q5.nodup, hql, hTcard]
      refine r_ifle (fun hc => ?_) (fun hc => ?_)
      · have h1 : vs.length ≤ 1 := by
          rw [h31, S6.r20] at hc
          omega
        refine r_skip ⟨by rw [if_pos h1], RPFrame.refl _ _ _ _ _, cov, up, rep, sz, top, qc, P0,
          ?_, hist0⟩
        rw [hfam]
        refine ⟨.refl, fun x y R₁ R₂ m1 m2 _ _ _ => ?_⟩
        unfold MinDegST.Reg.init at m1 m2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 m1
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 m2
        have : a = b := Finset.card_le_one.1 (hTcard ▸ h1) a (Finset.mem_filter.1 ha).1 b
          (Finset.mem_filter.1 hb).1
        rw [this]
      · have h1 : ¬ vs.length ≤ 1 := by
          rw [h31, S6.r20] at hc
          omega
        refine r_mono (rprocess_spec (W := W) le_rfl M S6 stamp P0 wr6 hist0) ?_
        rintro t σ' ⟨ht, r⟩
        refine ⟨?_, r⟩
        rw [if_neg h1]
        rw [hTcard] at ht
        omega
    refine r_seq (r_mono guard ?_)
    rintro t7 σ7 ⟨ht7, f7, cov', up', rep', sz', top', qc', P', hout7, hist7⟩
    obtain ⟨X, hX⟩ : ∃ X, X = rd σ7 W := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = rd σ7 (W + n) := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = rd σ7 (W + 2 * n) := ⟨_, rfl⟩
    have hH7 : Hist (eadj gs) path pr (init vs.toFinset (fun v => dF v ≤ k)) X Y A
        (fam cov' rep') := by rw [hX, hY, hA]; exact hist7.1
    obtain ⟨R0, hR0, huR⟩ := h.covered _ hout7
    obtain ⟨hsub, _, htree⟩ := hH7.tree h.pfun
    obtain ⟨Z0, hZ0, hZ0nd, hZ0m⟩ := htree R0 hR0 u huR
    have hZT : ∀ z ∈ Z0, z ∈ vs.toFinset := fun z hz => hsub R0 hR0 (hZ0m z hz).1
    have hZn : ∀ z ∈ Z0, z < n := fun z hz => hT z (hZT z hz)
    have hrecT : ∀ z ∈ Z0, ¬ dF z ≤ k → X z < n ∧ Y z < n ∧ A z < n := by
      intro z hz hs
      obtain ⟨a, b, c⟩ := (hZ0m z hz).2 hs
      exact ⟨hT _ (hsub R0 hR0 a), hT _ (hsub R0 hR0 b), hT _ (hsub R0 hR0 c)⟩
    have e7 : ∀ a, (a < 41 ∨ (77 ≤ a ∧ a < 103) ∨ (104 ≤ a ∧ a < 128) ∨ W + 3 * n ≤ a) →
        σ7 a = σ6 a := by
      intro a ha
      refine f7 a ?_ ?_ (fun v hv => ?_) ?_ ?_
      · clear * - ha hWlo hH
        omega
      · clear * - ha hWlo hH
        omega
      · have := hT v hv
        clear * - ha hWlo hH this
        omega
      · clear * - ha hWlo hH
        omega
      · intro v hv
        have := hT v hv
        clear * - ha hWlo hH this
        omega
    have S7 := f7.stat S6 hT hH le_rfl hWlo le_rfl
    have RP : RedPre n H0 V W k u σ7 := by
      refine ⟨hH, hWlo, by omega, S7.cn.r3, S7.cn.r7, S7.cn.r24, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e7 100 (by omega)]; exact wr6.r100
      · rw [e7 101 (by omega)]; exact wr6.r101
      · rw [e7 102 (by omega)]; exact wr6.r102
      · rw [e7 104 (by omega), hi6 104 (by omega)]; exact r104
      · rw [e7 105 (by omega), hi6 105 (by omega)]; exact r105
      · rw [e7 106 (by omega), hi6 106 (by omega)]; exact r106
      · rw [e7 110 (by omega), hi6 110 (by omega), k4 110 (by omega) (by omega) (by omega)]
        exact h3110
    have hdel7 : ∀ v < n, σ7 (W + 3 * n + v) = 0 := by
      intro v hv
      rw [e7 _ (Or.inr (Or.inr (Or.inr (by omega))))]
      exact zero6 _ (by omega)
    have cast : ∀ a, W ≤ a → a < W + 3 * n → σ7 a = (((σ7 a).toNat : ℕ) : ℤ) := fun a a1 a2 =>
      (Int.toNat_of_nonneg (hist7.2 a a1 a2)).symm
    refine r_seq (r_mono (reduce_spec (X := X) (Y := Y) (A := A) (dF := dF) RP hZ0 hZ0nd hZn hdel7
      (fun z hz => ⟨S7.d z (hZT z hz), by
        have := h.dF_le z ((hmemT z).1 (hZT z hz)); omega⟩)
      (fun z hz hs => by
        have := hZn z hz
        obtain ⟨a, b, c⟩ := hrecT z hz hs
        refine ⟨?_, ?_, ?_, a, b, c⟩
        · rw [hX]; exact cast _ (by omega) (by omega)
        · rw [hY]; exact cast _ (by omega) (by omega)
        · rw [hA]; exact cast _ (by omega) (by omega))) ?_)
    rintro t8 σ8 ⟨ht8, f8, D, hD, h822, h8out, h8del⟩
    obtain ⟨dl, hdl⟩ : ∃ dl, dl = mark (fun v => dF v ≤ k) A D := ⟨_, rfl⟩
    have hdlv : ∀ v < n, σ8 (W + 3 * n + v) = (dl v : ℤ) := by
      intro v hv
      rw [h8del v hv, hdl, mark]
      split <;> simp
    have hdl_le : ∀ v < n, dl v ≤ n := by
      intro v _
      rw [hdl, mark]
      split
      · rename_i hc
        have := (hrecT v (hD.mem_iff.1 hc.1) hc.2).2.2
        omega
      · omega
    have k8 : ∀ a, a ≠ 22 → (a < 120 ∨ 128 ≤ a) → a < W + 3 * n → σ8 a = σ6 a ∨ 41 ≤ a :=
      fun a a1 a2 a3 => by
        by_cases c : a < 41
        · exact Or.inl ((f8 a a1 a2 a3).trans (e7 a (Or.inl c)))
        · exact Or.inr (by omega)
    have h8reg : ∀ a, (a < 22 ∨ (104 ≤ a ∧ a < 120)) → σ8 a = σ4 a := by
      intro a ha
      have b : a ≠ 22 ∧ (a < 120 ∨ 128 ≤ a) ∧ a < W + 3 * n ∧
          (a < 41 ∨ (77 ≤ a ∧ a < 103) ∨ (104 ≤ a ∧ a < 128) ∨ W + 3 * n ≤ a) ∧
          (a < 22 ∨ (90 ≤ a ∧ a < 128) ∨ W ≤ a) := by
        clear * - ha hWlo hH
        omega
      rw [f8 a b.1 b.2.1 b.2.2.1, e7 a b.2.2.2.1, hi6 a b.2.2.2.2]
    have hPeq : B + 1 + (I.length - 2 * fs.length) + 2 * fs.length = B + 1 + Len := by
      rw [← hLen]; omega
    have inp8 : Seg σ8 (B + 1 + (I.length - 2 * fs.length)) (pairs fs) := by
      have s1 : Seg σ1 (B + 1 + (I.length - 2 * fs.length)) (pairs fs) := by
        intro i hi
        rw [pairs_length] at hi
        have e : (I.length - 2 * fs.length) + i < I.length := by omega
        have e2 := hseg1 _ e
        rw [Nat.add_assoc (B + 1), e2]
        congr 1
        have hsplit : I = ([n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++
            [gs.length] ++ pairs gs ++ [fs.length]) ++ pairs fs := by
          rw [hI]; simp [input4]
        have hpl : ([n, k, u, vs.length] ++ vs.flatMap (fun v => [v, dF v]) ++
            [gs.length] ++ pairs gs ++ [fs.length]).length = I.length - 2 * fs.length := by
          have := congrArg List.length hsplit
          rw [List.length_append, pairs_length] at this
          omega
        have : I[(I.length - 2 * fs.length) + i]? = (pairs fs)[i]? := by
          conv_lhs => arg 1; rw [hsplit]
          rw [← hsplit, hsplit, List.getElem?_append_right (by rw [← hsplit, hpl]; omega),
            ← hsplit, hpl, Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem e, List.getElem?_eq_getElem (by rw [pairs_length]; omega)] at this
        exact Option.some.inj this
      refine s1.congr (fun b b1 b2 => ?_)
      rw [pairs_length, hPeq] at b2
      have c : b ≠ 22 ∧ (b < 120 ∨ 128 ≤ b) ∧ b < W + 3 * n ∧ 128 ≤ b ∧ b < H0 := by
        clear * - b1 b2 hB hH0 hWlo
        omega
      obtain ⟨c1', c2', c3', c4', c5'⟩ := c
      have e76 : σ7 b = σ6 b := by
        refine f7 b ?_ ?_ (fun v hv => ?_) ?_ ?_
        · clear * - c4' c5' hWlo
          omega
        · clear * - c4' c5' hWlo
          omega
        · have := hT v hv
          clear * - c4' c5' hWlo this
          omega
        · clear * - c4' c5' hWlo
          omega
        · clear * - c4' c5' hWlo
          omega
      have e64 : σ6 b = σ4 b := by
        refine f46 b (Or.inr (Or.inr (by omega))) (fun v hv => ?_) ?_ ?_
        · have := hT v hv
          clear * - c4' c5' this
          omega
        · clear * - c4' c5'
          omega
        · clear * - c5'
          omega
      have e43 : σ4 b = σ3 b := k4 b (by omega) (by omega) (by omega)
      have e32 : σ3 b = σ2 b :=
        k3 b (by omega) (by omega) (by omega) (by omega) (Or.inl c5') (by omega)
      rw [f8 b c1' c2' c3', e76, e64, e43, e32]
      exact mem2 b (by omega)
    have EP : EPre n V (W + 3 * n) (B + 1 + (I.length - 2 * fs.length)) fs.length dl fs σ8 := by
      refine ⟨?_, ?_, ?_, rfl, hfsn, inp8, hdlv, hdl_le⟩
      · rw [h8reg 3 (by omega)]; exact cn4.r3
      · rw [h8reg 104 (by omega)]; exact r104
      · rw [h8reg 112 (by omega), k4 112 (by omega) (by omega) (by omega)]; exact h3112
    have hpre := pairs_adds_le (fun v => dF v ≤ k) X Y D
    have hDlen : D.length ≤ vs.length := by
      rw [hD.length_eq, ← hTcard, ← List.toFinset_card_of_nodup hZ0nd]
      exact Finset.card_le_card (fun z hz => hZT z (List.mem_toFinset.1 hz))
    have hBP : B + 1 + (I.length - 2 * fs.length) + 2 * fs.length ≤ H0 := by omega
    refine r_seq (r_mono (edges_spec (O := W + 5 * n + 1) (w0 := 0)
      (pre := pairs (adds (fun v => dF v ≤ k) X Y D)) EP h822 h8out (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (by rw [h8reg 111 (by omega), k4 111 (by omega) (by omega) (by omega)]; exact h3111) rfl) ?_)
    rintro t9 σ9 ⟨ht9, f9, h922, h9out⟩
    have h9reg : ∀ a, (a < 22 ∨ a = 106) → σ9 a = σ8 a := by
      intro a ha
      have b : a ≠ 22 ∧ a ≠ 111 ∧ a ≠ 113 ∧ (a < 123 ∨ 128 ≤ a) ∧
          a < W + 5 * n + 1 + (pairs (adds (fun v => dF v ≤ k) X Y D)).length := by
        clear * - ha hWlo hH
        omega
      exact f9 a b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2
    obtain ⟨out, hout⟩ : ∃ out, out = pairs (adds (fun v => dF v ≤ k) X Y D) ++
        pairs (kept dl fs) := ⟨_, rfl⟩
    rw [← hout] at h922 h9out
    have houtlen : out.length ≤ 2 * vs.length + 2 * fs.length := by
      rw [hout, List.length_append]
      have : (pairs (kept dl fs)).length ≤ 2 * fs.length := by
        rw [pairs_length]
        exact Nat.mul_le_mul_left _ (List.length_filter_le _ _)
      omega
    refine r_mono (fin_spec (O := W + 5 * n) (w := W + 5 * n + 1 + out.length)
      (by rw [h9reg 3 (by omega), h8reg 3 (by omega)]; exact cn4.r3) h922
      (by rw [h9reg 106 (by omega), h8reg 106 (by omega)]; exact r106) (by omega) (by omega)
      (by omega)) ?_
    rintro t10 σ10 ⟨ht10, h101, h10O, k10⟩
    refine ⟨?_, X, Y, A, fam cov' rep', hH7, hout7, fun Z hZ hZnd => ?_⟩
    · have hmc : 100 ≤ mc n := by unfold mc; omega
      have := hD.length_eq
      clear * - ht2 ht3 ht5 ht6 ht7 ht8 ht9 ht10 hTcard hDlen this
      rw [hTcard] at ht6
      by_cases h1 : vs.length ≤ 1
      · rw [if_pos h1] at ht7 ⊢
        omega
      · rw [if_neg h1] at ht7 ⊢
        omega
    · have e : Z = Z0 := hZ.unique hZ0
      refine ⟨D, e ▸ hD, fun out' ho => ?_⟩
      have e2 : out' = out := by rw [ho, hout, hdl]
      subst e2
      refine ⟨h101, ?_, ?_, houtlen⟩
      · rw [h10O]; congr 1; omega
      · refine h9out.congr (fun b b1 _ => k10 b (by omega) (by omega) (by omega))
  refine r_seq (r_mono (r_bounded hb1 main) ?_)
  rintro t2 σ2 ⟨⟨ht2, X, Y, A, Q, hH', hO, hout⟩, hb2⟩
  obtain ⟨R0, hR0, huR⟩ := h.covered _ hO
  obtain ⟨_, _, htree⟩ := hH'.tree h.pfun
  obtain ⟨Z0, hZ0, hZ0nd, _⟩ := htree R0 hR0 u huR
  obtain ⟨D0, hD0, hres⟩ := hout Z0 hZ0 hZ0nd
  obtain ⟨out, ho⟩ : ∃ out, out = pairs (adds (fun v => dF v ≤ k) X Y D0) ++
      pairs (kept (mark (fun v => dF v ≤ k) A D0) fs) := ⟨_, rfl⟩
  obtain ⟨h21, h2O, h2seg, hlen⟩ := hres out ho
  refine writeOut_spec σ2 (W + 5 * n) out.length h21 h2O (by omega) (by omega) hb2 (by omega) _ ?_
  intro t3 σ3 ht3 o0 oj
  refine ⟨?_, X, Y, A, Q, hH', hO, fun Z hZ hZnd => ?_⟩
  · have e : Z0.length = D0.length := hD0.length_eq.symm
    have s1 : (∑ v ∈ vs.toFinset, (25 * (eadj fs v).length + 20))
        ≤ 50 * fs.length + 20 * vs.length := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hTcard, smul_eq_mul]
      have := sum_eadj_le fs vs.toFinset
      omega
    have s2 : (∑ v ∈ vs.toFinset, pw n (eadj gs) v)
        ≤ 2 * gs.length * (mc n + 30) + 20 * vs.length := by
      unfold pw
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, hTcard, smul_eq_mul]
      have := Nat.mul_le_mul_right (mc n + 30) (sum_eadj_le gs vs.toFinset)
      omega
    have hmc : mc n ≤ 98 * (Nat.size n + 2) := by unfold mc fc; omega
    have eK : 20000 * (Nat.size n + 2) * (vs.length - 1 + gs.length + fs.length)
        = 20000 * ((Nat.size n + 2) * (vs.length - 1)) +
          20000 * ((Nat.size n + 2) * gs.length) +
          20000 * ((Nat.size n + 2) * fs.length) := by ring
    rw [eK]
    by_cases h1 : vs.length ≤ 1
    · rw [if_pos h1] at ht2
      omega
    · rw [if_neg h1] at ht2
      have m1 : 2 * gs.length * (mc n + 30) ≤ 256 * ((Nat.size n + 2) * gs.length) := by
        have := Nat.mul_le_mul_left (2 * gs.length)
          (show mc n + 30 ≤ 128 * (Nat.size n + 2) by omega)
        refine le_trans this (le_of_eq ?_)
        ring
      have m2 : 2 * vs.length * mc n ≤ 392 * ((Nat.size n + 2) * (vs.length - 1)) := by
        have := Nat.mul_le_mul (show 2 * vs.length ≤ 4 * (vs.length - 1) by omega) hmc
        refine le_trans this (le_of_eq ?_)
        ring
      omega
  · have e : Z = Z0 := hZ.unique hZ0
    refine ⟨D0, e ▸ hD0, fun out' ho' => ?_⟩
    have e2 : out' = out := by rw [ho', ho]
    subst e2
    refine ⟨o0, fun i hi => ?_⟩
    rw [oj (1 + i) (by omega) (by omega),
      show W + 5 * n + (1 + i) = W + 5 * n + 1 + i by omega]
    exact h2seg i hi

end MinDegST.Red
end

theorem solution : type_of% @MinDegST.Red.chk_reduction_prog_spec := @MinDegST.Red.chk_reduction_prog_spec
