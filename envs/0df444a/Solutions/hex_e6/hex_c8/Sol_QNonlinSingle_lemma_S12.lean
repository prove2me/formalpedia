-- Prove2me | solution 1 for QNonlinSingle.lemma_S12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:07:43.345608+00:00
-- url     : https://prove2.me/submissions/898f7742-4b4a-4f63-8f99-dc3313352cb5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Theorems.hex_6e.hex_e6.Thm_SubsysComplexity_Moments_eq_C38
import Theorems.hex_11.hex_9c.Thm_QNonlinSingle_lemma_S8
import Theorems.hex_b8.hex_d4.Thm_QNonlinSingle_lemma_S9
import Theorems.hex_a7.hex_72.Thm_QNonlinSingle_lemma_S11
open MeasureTheory Matrix
open scoped ComplexOrder

attribute [-instance] QAdvFew.PoQOracle.Supplement.instMeasurableUnitaryGroup

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace S3Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Σ_i ∏_l A_{π l}(i_{π l}, i_l)`. -/
def pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) : ℂ :=
  ∑ i : Fin m → ι, ∏ l, A (π l) (i (π l)) (i l)

lemma permTrace_eq_pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) :
    permTrace A π = pt A π := by
  unfold permTrace pt
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorProd, permOp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, mul_one]
    rw [← Equiv.prod_comp π]
    simp
  · intro j _ hj; rw [if_neg hj, mul_zero]
  · simp

lemma pt_zero {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (0, σ)) = (A 0).trace * pt (fun j => A j.succ) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  rw [Finset.mul_sum]
  rfl

lemma pt_succ {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (q : Fin m) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (q.succ, σ)) =
      pt (Function.update (fun j => A j.succ) q (A q.succ * A 0)) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fin.cons_zero, Fin.cons_succ]
  set j0 := σ.symm q with hj0
  have hσj0 : σ j0 = q := by rw [hj0, Equiv.apply_symm_apply]
  have hne : ∀ j, j ≠ j0 → σ j ≠ q := by
    intro j hj h; apply hj; rw [hj0, ← h, Equiv.symm_apply_apply]
  have hsw : ∀ j, j ≠ j0 → Equiv.swap 0 q.succ (σ j).succ = (σ j).succ := by
    intro j hj
    apply Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    intro h; exact hne j hj (Fin.succ_injective _ h)
  have hsw0 : Equiv.swap 0 q.succ (σ j0).succ = 0 := by rw [hσj0, Equiv.swap_apply_right]
  have hL : ∀ i0 : ι, ∏ j, A (Equiv.swap 0 q.succ (σ j).succ)
      ((Fin.cons i0 i' : Fin (m + 1) → ι) (Equiv.swap 0 q.succ (σ j).succ)) (i' j) =
      A 0 i0 (i' j0) * ∏ j ∈ Finset.univ.erase j0,
        Function.update (fun j => A j.succ) q (A q.succ * A 0) (σ j) (i' (σ j)) (i' j) := by
    intro i0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hsw0, Fin.cons_zero]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ≠ j0 := Finset.ne_of_mem_erase hj
    rw [hsw j hj', Fin.cons_succ, Function.update_of_ne (hne j hj')]
  simp only [hL]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hσj0, Function.update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  ring

lemma pt_fin_zero (A : Fin 0 → Matrix ι ι ℂ) (π : Equiv.Perm (Fin 0)) : pt A π = 1 := by
  unfold pt
  simp


lemma pt_one {m : ℕ} (A : Fin m → Matrix ι ι ℂ) : pt A 1 = ∏ l, (A l).trace := by
  unfold pt
  simp only [Equiv.Perm.coe_one, id_eq, Matrix.trace, Matrix.diag]
  rw [Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

lemma pt_const_conj {m : ℕ} (ρ : Matrix ι ι ℂ) (g π : Equiv.Perm (Fin m)) :
    pt (fun _ => ρ) (g * π * g⁻¹) = pt (fun _ => ρ) π := by
  unfold pt
  have h1 : ∀ i : Fin m → ι, ∏ l, ρ (i ((g * π * g⁻¹) l)) (i l) =
      ∏ l, ρ ((i ∘ g) (π l)) ((i ∘ g) l) := by
    intro i
    rw [← Equiv.prod_comp g]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    simp [Equiv.Perm.mul_apply]
  simp only [h1]
  let e : (Fin m → ι) ≃ (Fin m → ι) :=
    { toFun := fun i => i ∘ g
      invFun := fun i => i ∘ g.symm
      left_inv := fun i => by funext x; simp
      right_inv := fun i => by funext x; simp }
  exact Equiv.sum_comp e (fun i' => ∏ l, ρ (i' (π l)) (i' l))

lemma cycleRange_succ_eq {k : ℕ} (i : Fin (k + 1)) :
    (Fin.cycleRange i.succ : Equiv.Perm (Fin (k + 2))) =
      Equiv.Perm.decomposeFin.symm ((0 : Fin (k + 1)).succ, Fin.cycleRange i) := by
  ext j : 1
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Fin.cycleRange_of_lt (Fin.succ_pos i)]
    simp
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    rcases lt_trichotomy j i with h | h | h
    · have hjl : j < Fin.last k := lt_of_lt_of_le h (Fin.le_last i)
      have hv1 : ((j + 1 : Fin (k + 1)) : ℕ) = j + 1 := Fin.val_add_one_of_lt hjl
      have hjl' : j.succ < Fin.last (k + 1) := by
        rw [Fin.lt_def]; simp; omega
      have hv2 : ((j.succ + 1 : Fin (k + 2)) : ℕ) = j + 2 := by
        rw [Fin.val_add_one_of_lt hjl']; simp
      rw [Fin.cycleRange_of_lt (Fin.succ_lt_succ_iff.2 h), Fin.cycleRange_of_lt h]
      have h1 : (j + 1).succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : (j + 1).succ ≠ (0 : Fin (k + 1)).succ := by
        intro h'
        have hv := congrArg Fin.val h'
        simp only [Fin.val_succ, Fin.val_zero] at hv
        omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      ext
      rw [hv2, Fin.val_succ, hv1]
    · subst h
      rw [Fin.cycleRange_self, Fin.cycleRange_self, Equiv.swap_apply_right]
    · rw [Fin.cycleRange_of_gt (Fin.succ_lt_succ_iff.2 h), Fin.cycleRange_of_gt h]
      have h1 : j.succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : j.succ ≠ (0 : Fin (k + 1)).succ := by
        intro h'
        have := Fin.succ_injective _ h'
        rw [this] at h
        exact absurd h (Fin.not_lt_zero i)
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

section cyc

variable (ρ : Matrix ι ι ℂ) (hρ1 : ρ.trace = 1)
include hρ1

lemma pt_cycleRange : ∀ (k : ℕ) (i : Fin (k + 1)) (a : ℕ),
    pt (fun l : Fin (k + 1) => if l = 0 then ρ ^ a else ρ) (Fin.cycleRange i) =
      (ρ ^ (a + i)).trace := by
  intro k
  induction k with
  | zero =>
    intro i a
    have hi : i = 0 := by ext; have := i.isLt; simp only [Fin.val_zero]; omega
    subst hi
    rw [Fin.cycleRange_zero, pt_one]
    simp
  | succ k ih =>
    intro i a
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [Fin.cycleRange_zero, pt_one, Fin.prod_univ_succ]
      simp [Fin.succ_ne_zero, hρ1]
    · rw [cycleRange_succ_eq, pt_succ]
      have hfun : Function.update (fun j : Fin (k + 1) =>
          (fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) j.succ) 0
          ((fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) (0 : Fin (k + 1)).succ *
            (fun l : Fin (k + 2) => if l = 0 then ρ ^ a else ρ) 0) =
          fun l : Fin (k + 1) => if l = 0 then ρ ^ (a + 1) else ρ := by
        funext j
        by_cases hj : j = 0
        · subst hj
          rw [Function.update_self]
          simp [Fin.succ_ne_zero, pow_succ']
        · rw [Function.update_of_ne hj]
          simp [Fin.succ_ne_zero, hj]
      rw [hfun, ih i' (a + 1)]
      congr 2
      simp only [Fin.val_succ]
      ring

lemma pt_cycle {m : ℕ} (σ : Equiv.Perm (Fin m)) (hσ : σ.IsCycle) :
    pt (fun _ => ρ) σ = (ρ ^ σ.support.card).trace := by
  cases m with
  | zero => exact absurd hσ (by intro h; obtain ⟨x, _⟩ := h; exact Fin.elim0 x)
  | succ k =>
    have h2 := hσ.two_le_card_support
    have hle : σ.support.card ≤ k + 1 := by
      have := Finset.card_le_univ σ.support
      simpa using this
    set i : Fin (k + 1) := ⟨σ.support.card - 1, by omega⟩ with hi
    have hi0 : i ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp [hi] at this; omega
    have hct : (Fin.cycleRange i).cycleType = σ.cycleType := by
      rw [Fin.cycleType_cycleRange hi0, hσ.cycleType]
      congr 1
      simp [hi]; omega
    obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2 hct.symm)
    rw [← pt_const_conj ρ g σ, hg]
    have hfun : (fun _ : Fin (k + 1) => ρ) = fun l : Fin (k + 1) => if l = 0 then ρ ^ 1 else ρ := by
      funext l; split_ifs <;> simp
    rw [hfun, pt_cycleRange ρ hρ1 k i 1]
    congr 2
    simp [hi]; omega

lemma pt_split {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) (p : Fin m → Prop)
    [DecidablePred p] (hp : ∀ l, p (π l) ↔ p l) :
    pt A π = (∑ x : {l // p l} → ι, ∏ l : {l // p l},
        A (π l) (x ⟨π l, (hp l).2 l.2⟩) (x l)) *
      (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        A (π l) (y ⟨π l, fun h => l.2 ((hp l).1 h)⟩) (y l)) := by
  unfold pt
  rw [← Equiv.sum_comp (Equiv.piEquivPiSubtypeProd p (fun _ => ι)).symm, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [← Fintype.prod_subtype_mul_prod_subtype p]
  congr 1
  · refine Finset.prod_congr rfl (fun l _ => ?_)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos ((hp l).2 l.2), dif_pos l.2]
  · refine Finset.prod_congr rfl (fun l _ => ?_)
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg (fun h => l.2 ((hp l).1 h)),
      dif_neg l.2]

lemma sum_prod_diag {S : Type} [Fintype S] [DecidableEq S] :
    ∑ y : S → ι, ∏ l : S, ρ (y l) (y l) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : S) (a : ι) => ρ a a)]
  rw [Finset.prod_const, show ∑ a, ρ a a = 1 from hρ1, one_pow]

lemma pt_disjoint {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (h : σ.Disjoint τ) :
    pt (fun _ => ρ) (σ * τ) = pt (fun _ => ρ) σ * pt (fun _ => ρ) τ := by
  classical
  let p : Fin m → Prop := fun l => σ l ≠ l
  have hσp : ∀ l, p (σ l) ↔ p l := by
    intro l; simp only [p, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  have hτfix : ∀ l, p l → τ l = l := fun l hl => (h l).resolve_left hl
  have hστ' : ∀ l, ¬ p l → σ (τ l) = τ l := by
    intro l hl
    simp only [p, ne_eq, not_not] at hl
    rcases h (τ l) with h1 | h1
    · exact h1
    · have : τ l = l := τ.injective h1
      rw [this, hl]
  have hτp : ∀ l, p (τ l) ↔ p l := by
    intro l
    by_cases hl : p l
    · rw [hτfix l hl]
    · have := hστ' l hl
      simp only [p, ne_eq, not_not] at hl ⊢
      constructor
      · intro h'; exact absurd this h'
      · intro h'; exact absurd hl h'
  have hστp : ∀ l, p ((σ * τ) l) ↔ p l := by
    intro l
    rw [Equiv.Perm.mul_apply]
    by_cases hl : p l
    · rw [hτfix l hl]; exact hσp l
    · rw [hστ' l hl]; exact hτp l
  rw [pt_split ρ hρ1 (fun _ => ρ) (σ * τ) p hστp, pt_split ρ hρ1 (fun _ => ρ) σ p hσp,
    pt_split ρ hρ1 (fun _ => ρ) τ p hτp]
  have e1 : (∑ x : {l // p l} → ι, ∏ l : {l // p l},
      (fun _ => ρ) ((σ * τ) l) (x ⟨(σ * τ) l, (hστp l).2 l.2⟩) (x l)) =
      ∑ x : {l // p l} → ι, ∏ l : {l // p l}, (fun _ => ρ) (σ l) (x ⟨σ l, (hσp l).2 l.2⟩) (x l) := by
    refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨(σ * τ) l, (hστp l).2 l.2⟩ : {l // p l}) = ⟨σ l, (hσp l).2 l.2⟩ := by
      apply Subtype.ext; simp only [Equiv.Perm.mul_apply, hτfix l l.2]
    rw [this]
  have e2 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
      (fun _ => ρ) ((σ * τ) l) (y ⟨(σ * τ) l, fun h => l.2 ((hστp l).1 h)⟩) (y l)) =
      ∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
        (fun _ => ρ) (τ l) (y ⟨τ l, fun h => l.2 ((hτp l).1 h)⟩) (y l) := by
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨(σ * τ) l, fun h => l.2 ((hστp l).1 h)⟩ : {l // ¬ p l}) =
        ⟨τ l, fun h => l.2 ((hτp l).1 h)⟩ := by
      apply Subtype.ext; simp only [Equiv.Perm.mul_apply, hστ' l l.2]
    rw [this]
  have e3 : (∑ y : {l // ¬ p l} → ι, ∏ l : {l // ¬ p l},
      (fun _ => ρ) (σ l) (y ⟨σ l, fun h => l.2 ((hσp l).1 h)⟩) (y l)) = 1 := by
    rw [← sum_prod_diag ρ hρ1 (S := {l // ¬ p l})]
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨σ l, fun h => l.2 ((hσp l).1 h)⟩ : {l // ¬ p l}) = l := by
      apply Subtype.ext
      have := l.2
      simp only [p, ne_eq, not_not] at this
      exact this
    rw [this]
  have e4 : (∑ x : {l // p l} → ι, ∏ l : {l // p l},
      (fun _ => ρ) (τ l) (x ⟨τ l, (hτp l).2 l.2⟩) (x l)) = 1 := by
    rw [← sum_prod_diag ρ hρ1 (S := {l // p l})]
    refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
    have : (⟨τ l, (hτp l).2 l.2⟩ : {l // p l}) = l := Subtype.ext (hτfix l l.2)
    rw [this]
  rw [e1, e2, e3, e4, mul_one, one_mul]

theorem pt_eq_cycleType {m : ℕ} (π : Equiv.Perm (Fin m)) :
    pt (fun _ => ρ) π = (π.cycleType.map (fun j => (ρ ^ j).trace)).prod := by
  induction π using Equiv.Perm.cycle_induction_on with
  | base_one => rw [pt_one, Equiv.Perm.cycleType_one]; simp [hρ1]
  | base_cycles σ hσ => rw [pt_cycle ρ hρ1 σ hσ, hσ.cycleType]; simp
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [pt_disjoint ρ hρ1 σ τ hd, hσ, hτ, hd.cycleType_mul, Multiset.map_add, Multiset.prod_add]

end cyc

lemma trace_pow_real (ρ : Matrix ι ι ℂ) (hH : ρ.IsHermitian) (j : ℕ) :
    (ρ ^ j).trace = (((ρ ^ j).trace.re : ℝ) : ℂ) := by
  have h := hH.pow j
  have h2 : star (ρ ^ j).trace = (ρ ^ j).trace := by rw [← Matrix.trace_conjTranspose, h.eq]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

lemma zeta_eq (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) (k : ℕ) :
    zeta ρ k = ((k.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin k), cycWeight (moment ρ) π := by
  unfold zeta
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hterm : ∀ π : Equiv.Perm (Fin k), permTrace (fun _ => ρ) π = ((cycWeight (moment ρ) π : ℝ) : ℂ) := by
    intro π
    rw [permTrace_eq_pt, pt_eq_cycleType ρ hρ.2]
    unfold cycWeight
    rw [hm1, one_pow, mul_one]
    rw [show (((Multiset.map (moment ρ) π.cycleType).prod : ℝ) : ℂ) =
        Complex.ofRealHom (Multiset.map (moment ρ) π.cycleType).prod from rfl, map_multiset_prod,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro j _
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    exact trace_pow_real ρ hρ.1.1 j
  simp only [hterm]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]


end S3Aux

namespace S1Aux

/-- Two left-invariant probability measures on compact groups, related by an
anti-homomorphism-like map, give the same integrals (Fubini argument). -/
theorem integral_comp_eq_of_leftInv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    [mG : MeasurableSpace G] [mH : MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    [CompactSpace G] [CompactSpace H] [SecondCountableTopology G] [SecondCountableTopology H]
    [ContinuousMul G] [ContinuousMul H]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (lam : Measure H) [IsProbabilityMeasure lam] [lam.IsMulLeftInvariant]
    (Φ : G → H) (hΦ : Continuous Φ) (Ψ : H → G) (hΦΨ : ∀ (g : G) (h : H), Φ g * h = Φ (Ψ h * g))
    (F : H → ℝ) (hF : Continuous F) :
    ∫ g, F (Φ g) ∂μ = ∫ h, F h ∂lam := by
  have hc : Continuous (Function.uncurry fun (g : G) (h : H) => F (Φ g * h)) :=
    hF.comp ((hΦ.comp continuous_fst).mul continuous_snd)
  have hint : Integrable (Function.uncurry fun (g : G) (h : H) => F (Φ g * h)) (μ.prod lam) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∫ h, F h ∂lam = ∫ g, ∫ h, F (Φ g * h) ∂lam ∂μ := by
    simp_rw [integral_mul_left_eq_self (μ := lam) F]
    simp
  have h2 : ∫ g, F (Φ g) ∂μ = ∫ h, ∫ g, F (Φ g * h) ∂μ ∂lam := by
    simp_rw [hΦΨ]
    simp_rw [integral_mul_left_eq_self (μ := μ) (fun g => F (Φ g))]
    simp
  rw [h1, h2, integral_integral_swap hint]

instance secondCountable_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- `Fin d ≃ Fin d × Unit`. -/
def eU (d : ℕ) : Fin d ≃ Fin d × Unit := (Equiv.prodPUnit (Fin d)).symm

lemma reindex_star_mem {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (V : Matrix m m ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ) :
    Matrix.reindex e e (star V) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hV' : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.reindex_apply, Matrix.star_eq_conjTranspose (Matrix.submatrix _ _ _),
    Matrix.conjTranspose_submatrix, ← Matrix.star_eq_conjTranspose, star_star,
    Matrix.submatrix_mul_equiv, hV', Matrix.submatrix_one_equiv]

/-- `Φ(V) = reindex(V†)`. -/
def Phi (d : ℕ) (V : U d) : Matrix.unitaryGroup (Fin d × Unit) ℂ :=
  ⟨Matrix.reindex (eU d) (eU d) (star (V : Matrix (Fin d) (Fin d) ℂ)),
    reindex_star_mem _ _ V.2⟩

/-- `Ψ(W) = reindex⁻¹(W†)`. -/
def Psi (d : ℕ) (W : Matrix.unitaryGroup (Fin d × Unit) ℂ) : U d :=
  ⟨Matrix.reindex (eU d).symm (eU d).symm (star (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)),
    reindex_star_mem _ _ W.2⟩

lemma continuous_Phi (d : ℕ) : Continuous (Phi d) := by
  unfold Phi
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.star).matrix_reindex _ _

lemma Phi_mul (d : ℕ) (V : U d) (W : Matrix.unitaryGroup (Fin d × Unit) ℂ) :
    Phi d V * W = Phi d (Psi d W * V) := by
  apply Subtype.ext
  show Matrix.reindex (eU d) (eU d) (star (V : Matrix (Fin d) (Fin d) ℂ)) *
      (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ) =
    Matrix.reindex (eU d) (eU d) (star (Matrix.reindex (eU d).symm (eU d).symm
      (star (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)) * (V : Matrix (Fin d) (Fin d) ℂ)))
  rw [star_mul]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.submatrix_mul_equiv (e₂ := (eU d).symm)]
  simp [Matrix.submatrix_submatrix]

open QAdvFew.PoQOracle.Supplement in
lemma overlap_Phi (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (V : U d) (x : Fin d) :
    SubsysComplexity.Moments.overlap
      (SubsysComplexity.Moments.reducedState
        ((Phi d V : Matrix.unitaryGroup (Fin d × Unit) ℂ) : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)
        (EuclideanSpace.single (x, ()) (1 : ℂ))) ρ = bornProb ρ V x := by
  have hR : SubsysComplexity.Moments.reducedState
        ((Phi d V : Matrix.unitaryGroup (Fin d × Unit) ℂ) : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)
        (EuclideanSpace.single (x, ()) (1 : ℂ)) =
      Matrix.of fun a a' => star ((V : Matrix (Fin d) (Fin d) ℂ) x a) * (V : Matrix (Fin d) (Fin d) ℂ) x a' := by
    ext a a'
    simp [SubsysComplexity.Moments.reducedState, SubsysComplexity.Moments.ptraceB,
      SubsysComplexity.Moments.pureProj, Matrix.mul_apply, PiLp.single_apply, Phi, eU,
      Matrix.reindex_apply, Matrix.conjTranspose_apply, Matrix.star_apply]
  rw [hR]
  unfold SubsysComplexity.Moments.overlap bornProb
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.star_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

lemma continuous_overlap_pow (d k : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (ψ : EuclideanSpace ℂ (Fin d × Unit)) :
    Continuous (fun W : Matrix.unitaryGroup (Fin d × Unit) ℂ =>
      SubsysComplexity.Moments.overlap
        (SubsysComplexity.Moments.reducedState (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ) ψ) ρ ^ k) := by
  unfold SubsysComplexity.Moments.overlap SubsysComplexity.Moments.reducedState
  have hW : Continuous (fun W : Matrix.unitaryGroup (Fin d × Unit) ℂ =>
      (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)) := continuous_subtype_val
  have hM : Continuous (fun W : Matrix.unitaryGroup (Fin d × Unit) ℂ =>
      (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ) * SubsysComplexity.Moments.pureProj ψ *
        (W : Matrix (Fin d × Unit) (Fin d × Unit) ℂ)ᴴ) :=
    (hW.matrix_mul continuous_const).matrix_mul hW.matrix_conjTranspose
  have hP : Continuous (fun X : Matrix (Fin d × Unit) (Fin d × Unit) ℂ =>
      SubsysComplexity.Moments.ptraceB X) := by
    unfold SubsysComplexity.Moments.ptraceB
    refine continuous_pi fun a => continuous_pi fun a' => ?_
    exact continuous_finsetSum _ fun b _ =>
      (continuous_apply (a', b)).comp (continuous_apply (a, b))
  exact ((Complex.continuous_re.comp (((hP.comp hM).matrix_mul continuous_const).matrix_trace)).pow k)

open QAdvFew.PoQOracle.Supplement in
lemma haar_born_pow_C38 (d k : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) :
    ∫ V, bornProb ρ V x ^ k ∂μH =
      (∑ π : Equiv.Perm (Fin k), ((Fintype.card Unit : ℝ) ^ SubsysComplexity.Moments.numCycles π *
          ((SubsysComplexity.Moments.cycleParts π).map (fun m => (ρ ^ m).trace.re)).prod)) /
        ∏ i ∈ Finset.Icc 1 k, ((Fintype.card (Fin d) * Fintype.card Unit : ℕ) + k - i : ℝ) := by
  obtain ⟨hP, hL, hR⟩ := hH
  haveI hHL : @Measure.IsMulLeftInvariant _ (instMeasurableUnitaryGroup (Fin d × Unit)) _
      (haarU (Fin d × Unit)) := by
    unfold haarU
    exact @Measure.isMulLeftInvariant_haarMeasure _ _ _ _ (instMeasurableUnitaryGroup (Fin d × Unit))
      (instBorelUnitaryGroup _) _
  have hψ : ‖(EuclideanSpace.single ((x, ()) : Fin d × Unit) (1 : ℂ))‖ = 1 := by simp
  have key := integral_comp_eq_of_leftInv (mH := instMeasurableUnitaryGroup (Fin d × Unit))
    μH (haarU (Fin d × Unit)) (Phi d) (continuous_Phi d) (Psi d) (Phi_mul d) _
    (continuous_overlap_pow d k ρ (EuclideanSpace.single (x, ()) 1))
  simp only [overlap_Phi] at key
  rw [key]
  exact SubsysComplexity.Moments.eq_C38 k _ hψ ρ ⟨hρ.1, hρ.2⟩

lemma moment_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) : moment ρ 1 = 1 := by
  unfold moment; rw [pow_one, hρ.2]; simp

lemma sum_parts {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (k : ℕ) :
    (∑ π : Equiv.Perm (Fin k), ((Fintype.card Unit : ℝ) ^ SubsysComplexity.Moments.numCycles π *
          ((SubsysComplexity.Moments.cycleParts π).map (fun m => (ρ ^ m).trace.re)).prod)) =
      (k.factorial : ℝ) * zeta ρ k := by
  rw [S3Aux.zeta_eq ρ hρ k, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  simp only [Fintype.card_unit, Nat.cast_one, one_pow, one_mul]
  unfold SubsysComplexity.Moments.cycleParts cycWeight
  rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add]
  have hm1 : (ρ ^ 1).trace.re = 1 := moment_one ρ hρ
  have hm1' : moment ρ 1 = 1 := moment_one ρ hρ
  rw [hm1']
  simp only [Multiset.map_replicate, Multiset.prod_replicate, hm1, one_pow, mul_one]
  rfl

lemma prod_Icc_eq (d k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, ((Fintype.card (Fin d) * Fintype.card Unit : ℕ) + k - i : ℝ) =
      (k.factorial : ℝ) * kappa d k := by
  simp only [Fintype.card_fin, Fintype.card_unit, mul_one]
  have h1 : ∏ i ∈ Finset.Icc 1 k, ((d : ℝ) + k - i) = ∏ j ∈ Finset.range k, ((d : ℝ) + j) := by
    refine Finset.prod_nbij' (fun i => k - i) (fun j => k - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [Nat.cast_sub hi.2]; ring
  rw [h1]
  have h2 : ((d.ascFactorial k : ℕ) : ℝ) = ∏ j ∈ Finset.range k, ((d : ℝ) + j) := by
    rw [Nat.ascFactorial_eq_prod_range]; push_cast; rfl
  rw [← h2, Nat.ascFactorial_eq_factorial_mul_choose', kappa, Nat.add_comm d k]
  push_cast; ring

lemma kappa_pos (d k : ℕ) (hd : 0 < d) : 0 < kappa d k := by
  unfold kappa
  have : 0 < (k + d - 1).choose k := Nat.choose_pos (by omega)
  exact_mod_cast this

lemma haar_born (d k : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) :
    ∫ V, bornProb ρ V x ^ k ∂μH = zeta ρ k / kappa d k := by
  have hd : 0 < d := Fin.pos x
  rw [haar_born_pow_C38 d k ρ hρ μH hH x, sum_parts ρ hρ k, prod_Icc_eq d k]
  have h1 : (0 : ℝ) < k.factorial := by positivity
  have h2 := kappa_pos d k hd
  field_simp

/-- `(VρV†)_{xx}` is real for Hermitian `ρ`. -/
lemma born_ofReal {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) (V : U d)
    (x : Fin d) :
    ((bornProb ρ V x : ℝ) : ℂ) =
      ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x := by
  have hH : ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.star_eq_conjTranspose]
    simp [Matrix.conjTranspose_mul, hρ.eq, Matrix.mul_assoc]
  unfold bornProb
  have := hH.apply x x
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have h2 := congrArg Complex.im this
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith

lemma born_pow_eq {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian) (V : U d)
    (x : Fin d) (k : ℕ) :
    bornProb ρ V x ^ k = (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
      (∏ j, ρ (a j) (b j)) *
        tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)).re := by
  have h0 : ((bornProb ρ V x ^ k : ℝ) : ℂ) =
      (((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x) ^ k := by
    rw [Complex.ofReal_pow, born_ofReal ρ hρ V x]
  have h1 : (((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x) ^ k =
      ∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
        (∏ j, ρ (a j) (b j)) *
          tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b) := by
    have hz : ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
        ∑ l, ∑ m, (V : Matrix (Fin d) (Fin d) ℂ) x l * ρ l m *
          star ((V : Matrix (Fin d) (Fin d) ℂ) x m) := by
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hz, ← Fin.prod_const, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold tensorMoment
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  calc bornProb ρ V x ^ k = (((bornProb ρ V x ^ k : ℝ) : ℂ)).re := (Complex.ofReal_re _).symm
    _ = _ := by rw [h0, h1]

open scoped Matrix.Norms.L2Operator in
lemma integral_tensorMoment_entry {d : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (t : ℕ)
    (p q : MIdx d t) :
    ∫ V, tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ) p q ∂ν = momentOp ν t p q := by
  have hcont : Continuous (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) := by
    unfold tensorMoment
    refine continuous_matrix fun p q => ?_
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : Integrable (fun V : U d => tensorMoment t (V : Matrix (Fin d) (Fin d) ℂ)) ν :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Matrix (MIdx d t) (MIdx d t) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)
  have := ContinuousLinearMap.integral_comp_comm L hint
  simpa [L, momentOp] using this

lemma integral_born_pow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian)
    (ν : Measure (U d)) [IsFiniteMeasure ν] (x : Fin d) (k : ℕ) :
    ∫ V, bornProb ρ V x ^ k ∂ν = (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
      (∏ j, ρ (a j) (b j)) * momentOp ν k (fun _ => x, fun _ => x) (a, b)).re := by
  simp_rw [born_pow_eq ρ hρ _ x k]
  have hcont : ∀ a b : Fin k → Fin d, Continuous (fun V : U d =>
      (∏ j, ρ (a j) (b j)) *
        tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) := by
    intro a b
    refine continuous_const.mul ?_
    unfold tensorMoment
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : ∀ a b : Fin k → Fin d, Integrable (fun V : U d =>
      (∏ j, ρ (a j) (b j)) *
        tensorMoment k (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) ν :=
    fun a b => (hcont a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_re (integrable_finset_sum _ fun a _ =>
    integrable_finset_sum _ fun b _ => hint a b)).trans ?_
  show Complex.re _ = Complex.re _
  congr 1
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, integral_tensorMoment_entry]

lemma design_born_pow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian)
    (μH ν : Measure (U d)) (k : ℕ) (hH : IsHaarProb μH) (hν : IsExactDesign μH ν k) (x : Fin d) :
    ∫ V, bornProb ρ V x ^ k ∂ν = ∫ V, bornProb ρ V x ^ k ∂μH := by
  haveI := hν.1; haveI := hH.1
  rw [integral_born_pow ρ hρ ν x k, integral_born_pow ρ hρ μH x k, hν.2]

lemma bornProb_nonneg {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (V : U d)
    (x : Fin d) : 0 ≤ bornProb ρ V x := by
  unfold bornProb
  have hpsd : ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]; exact hρ.1.mul_mul_conjTranspose_same _
  have := hpsd.diag_nonneg (i := x)
  exact (Complex.le_def.mp this).1

lemma sum_bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (V : U d) :
    ∑ x, bornProb ρ V x = 1 := by
  unfold bornProb
  rw [← Complex.re_sum]
  have hVV : star (V : Matrix (Fin d) (Fin d) ℂ) * (V : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  have : ∑ x, ((V : Matrix (Fin d) (Fin d) ℂ) * ρ * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
      ρ.trace := by
    change Matrix.trace _ = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  rw [this, hρ.2]; simp

lemma continuous_bornProb {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (x : Fin d) :
    Continuous (fun V : U d => bornProb ρ V x) := by
  unfold bornProb
  exact Complex.continuous_re.comp
    (((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.star).matrix_elem _ _)

lemma expect_setting_snd {d NM : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : (Fin NM → Fin d) → ℝ) :
    expect (cbneSetting ν ρ NM) (fun x => f x.2) =
      ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f b ∂ν := by
  have hcontP : ∀ b : Fin NM → Fin d, Continuous (fun V : U d => ∏ i, bornProb ρ V (b i)) :=
    fun b => continuous_finset_prod _ fun i _ => continuous_bornProb ρ (b i)
  have hintP : ∀ b : Fin NM → Fin d, Integrable (fun V : U d => ∏ i, bornProb ρ V (b i)) ν :=
    fun b => (hcontP b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ (b : Fin NM → Fin d) (V : U d), 0 ≤ ∏ i, bornProb ρ V (b i) :=
    fun b V => Finset.prod_nonneg fun i _ => bornProb_nonneg ρ hρ V (b i)
  haveI : ∀ b : Fin NM → Fin d,
      IsFiniteMeasure (ν.withDensity fun V => ENNReal.ofReal (∏ i, bornProb ρ V (b i))) :=
    fun b => isFiniteMeasure_withDensity_ofReal (hintP b).2
  have hmeas : Measurable (fun x : U d × (Fin NM → Fin d) => f x.2) :=
    (measurable_of_finite f).comp measurable_snd
  unfold expect cbneSetting settingLaw
  rw [integral_finsetSum_measure]
  · rw [integral_finset_sum _ (fun b _ => (hintP b).mul_const _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_map (show Measurable (fun V : U d => (V, b)) from
      measurable_id.prodMk measurable_const).aemeasurable hmeas.aestronglyMeasurable]
    dsimp only
    rw [integral_const, integral_mul_const, smul_eq_mul]
    congr 1
    rw [Measure.real, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hintP b) (Filter.Eventually.of_forall (hnn b)),
      ENNReal.toReal_ofReal (integral_nonneg (hnn b))]
  · intro b _
    refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ c, |f c|)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun c => |f c|) (fun c _ => abs_nonneg _) (Finset.mem_univ x.2)

lemma indicator_allEqual {d NM : ℕ} (S : Finset (Fin NM)) (hS : S.Nonempty)
    (b : Fin NM → Fin d) :
    (if AllEqualOn b S then (1:ℝ) else 0) = ∑ x : Fin d, ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) := by
  simp_rw [Finset.prod_boole]
  by_cases h : AllEqualOn b S
  · obtain ⟨i0, hi0⟩ := hS
    have hx : ∀ x, (∀ i ∈ S, b i = x) ↔ x = b i0 :=
      fun x => ⟨fun hx => (hx i0 hi0).symm, fun hx i hi => hx ▸ h i hi i0 hi0⟩
    simp_rw [hx]
    simp [h]
  · have hx : ∀ x, ¬ (∀ i ∈ S, b i = x) :=
      fun x hx => h (fun i hi j hj => (hx i hi).trans (hx j hj).symm)
    simp [hx, h]

lemma sum_prod_allEqual {d NM : ℕ} (P : Fin d → ℝ) (hP : ∑ y, P y = 1) (S : Finset (Fin NM))
    (hS : S.Nonempty) :
    ∑ b : Fin NM → Fin d, (∏ i, P (b i)) * (if AllEqualOn b S then (1:ℝ) else 0) =
      ∑ x, P x ^ S.card := by
  simp_rw [indicator_allEqual S hS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have h1 : ∀ b : Fin NM → Fin d, (∏ i, P (b i)) * ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) =
      ∏ i, (P (b i) * (if i ∈ S then (if b i = x then (1:ℝ) else 0) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i y => P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1))]
  have h2 : ∀ i, ∑ y, P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1) =
      if i ∈ S then P x else 1 := by
    intro i
    split_ifs with hi
    · simp
    · simp [hP]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end S1Aux

namespace S1Aux

lemma expect_Mhat_eq (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensity ρ) (ν : Measure (U (2 ^ n)))
    [IsFiniteMeasure ν] :
    expect (cbneSetting ν ρ NM) (fun x => Mhat k x.2) =
      kappa (2 ^ n) k / ((2 ^ n : ℕ) : ℝ) * ∑ x, ∫ V, bornProb ρ V x ^ k ∂ν := by
  have hd : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hC : (0 : ℝ) < (NM.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkNM
  rw [S1Aux.expect_setting_snd ν ρ hρ (fun b => Mhat (d := 2 ^ n) k b)]
  have hpt : ∀ V : U (2 ^ n), ∑ b : Fin NM → Fin (2 ^ n),
      (∏ i, bornProb ρ V (b i)) * Mhat (d := 2 ^ n) k b =
      kappa (2 ^ n) k / ((2 ^ n : ℕ) : ℝ) * ∑ x, bornProb ρ V x ^ k := by
    intro V
    have hS : ∀ S ∈ kSubsets NM k, ∑ b : Fin NM → Fin (2 ^ n),
        (∏ i, bornProb ρ V (b i)) * (if AllEqualOn b S then (1:ℝ) else 0) =
          ∑ x, bornProb ρ V x ^ k := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [S1Aux.sum_prod_allEqual _ (S1Aux.sum_bornProb ρ hρ V) S hne, hcard]
    unfold Mhat
    simp only [Finset.natCast_card_filter]
    have h1 : ∀ b : Fin NM → Fin (2 ^ n), (∏ i, bornProb ρ V (b i)) *
        (kappa (2 ^ n) k / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, (if AllEqualOn b S then (1:ℝ) else 0)) =
        kappa (2 ^ n) k / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, (∏ i, bornProb ρ V (b i)) * (if AllEqualOn b S then (1:ℝ) else 0) := by
      intro b
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => by ring)
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hS, Finset.sum_const, kSubsets,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_finset_sum _ (fun x _ =>
    (show Continuous (fun V : U (2 ^ n) => bornProb ρ V x ^ k) from
      (S1Aux.continuous_bornProb ρ x).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]

/-- A PSD factorization `A = Bᴴ B`. -/
lemma psd_factor {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) :
    ∃ B : Matrix ι ι ℂ, A = Bᴴ * B := by
  set U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  refine ⟨Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) * star U, ?_⟩
  conv_lhs => rw [hA.1.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [show (Matrix.diagonal (star fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)) by
    congr 1; funext i; simp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  simp only [Function.comp_apply]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_nonneg i)]
  rfl

end S1Aux

namespace S1Aux

lemma psd_pair_nonneg {d k : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (X : Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)
    (hX : X.PosSemidef) (c : Fin k → Fin d) :
    0 ≤ (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) * X (a, c) (b, c)).re := by
  obtain ⟨B, hB⟩ := psd_factor ρ hρ
  set v : (Fin k → Fin d) → (Fin k → Fin d) → ℂ := fun m a => ∏ j, B (m j) (a j) with hv
  have hR : ∀ a b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) =
      ∑ m : Fin k → Fin d, (starRingEnd ℂ) (v m a) * v m b := by
    intro a b
    have : ∀ j, ρ (a j) (b j) = ∑ l, (starRingEnd ℂ) (B l (a j)) * B l (b j) := by
      intro j; rw [hB, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
    simp_rw [this]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hv]; dsimp only
    rw [map_prod, ← Finset.prod_mul_distrib]
  have hY := hX.submatrix (fun a : Fin k → Fin d => (a, c))
  have hterm : ∀ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) =
        ∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
          (starRingEnd ℂ) (v m a) * v m b * X (a, c) (b, c) := by
    intro m
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [Complex.star_def]
    ring
  have hsum : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) * X (a, c) (b, c)) =
      ∑ m : Fin k → Fin d,
        star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) := by
    simp_rw [hterm, hR, Finset.sum_mul]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hsum]
  have : 0 ≤ ∑ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) :=
    Finset.sum_nonneg (fun m _ => hY.dotProduct_mulVec_nonneg (v m))
  exact (Complex.le_def.mp this).1

/-- Under a `μ`-approximate design, the single-row moment is within the factor `1 ± μ` of Haar. -/
lemma approx_born_pow {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (μH ν : Measure (U d)) (k : ℕ) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν k mu) (x : Fin d) :
    (1 - mu) * ∫ V, bornProb ρ V x ^ k ∂μH ≤ ∫ V, bornProb ρ V x ^ k ∂ν ∧
      ∫ V, bornProb ρ V x ^ k ∂ν ≤ (1 + mu) * ∫ V, bornProb ρ V x ^ k ∂μH := by
  haveI := hν.1; haveI := hH.1
  rw [integral_born_pow ρ hρ.1 ν x k, integral_born_pow ρ hρ.1 μH x k]
  have h1 := psd_pair_nonneg ρ hρ _ hν.2.1 (fun _ => x)
  have h2 := psd_pair_nonneg ρ hρ _ hν.2.2 (fun _ => x)
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiTwirl, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re] at h1 h2
  have e1 : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
      (((1 - mu : ℝ) : ℂ) * momentOp μH k (fun _ => x, fun _ => x) (a, b))).re =
      (1 - mu) * (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
        momentOp μH k (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  have e2 : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
      (((1 + mu : ℝ) : ℂ) * momentOp μH k (fun _ => x, fun _ => x) (a, b))).re =
      (1 + mu) * (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, ρ (a j) (b j)) *
        momentOp μH k (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> linarith

end S1Aux

namespace S1Aux

lemma bornProb_add_smul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (V : U d) (x : Fin d) :
    bornProb (A + (c : ℂ) • B) V x = bornProb A V x + c * bornProb B V x := by
  unfold bornProb
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Complex.add_re, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

lemma bornProb_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) (V : U d) (x : Fin d) :
    bornProb ((c : ℂ) • A) V x = c * bornProb A V x := by
  unfold bornProb
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]

lemma permTrace_smul {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (π : Equiv.Perm (Fin m)) :
    permTrace (fun _ => c • A) π = c ^ m * permTrace (fun _ => A) π := by
  rw [S3Aux.permTrace_eq_pt, S3Aux.permTrace_eq_pt]
  unfold S3Aux.pt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma trace_re_nonneg {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.PosSemidef) :
    0 ≤ O.trace.re := (Complex.le_def.mp hO.trace_nonneg).1

lemma trace_ofReal {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) :
    ((O.trace.re : ℝ) : ℂ) = O.trace := by
  have h2 : star O.trace = O.trace := by rw [← Matrix.trace_conjTranspose, hO.eq]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

lemma sigma_density {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.PosSemidef) (t : ℝ) (ht : 0 ≤ t) :
    IsDensity ((((1 + t * O.trace.re)⁻¹ : ℝ) : ℂ) • (ρ + (t : ℂ) • O)) := by
  have hτ := trace_re_nonneg O hO
  have hpos : 0 < 1 + t * O.trace.re := by positivity
  constructor
  · refine Matrix.PosSemidef.smul (hρ.1.add (hO.smul ?_)) ?_
    · exact Complex.zero_le_real.mpr ht
    · exact Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)
  · rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hρ.2, ← trace_ofReal O hO.1,
      smul_eq_mul, smul_eq_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      Complex.ofReal_re, inv_mul_cancel₀ hpos.ne']

lemma haar_mixed_t {d : ℕ} (m : ℕ) (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.PosSemidef) (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) (t : ℝ)
    (ht : 0 ≤ t) :
    ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ m ∂μH =
      ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        permTrace (fun _ => ρ + (t : ℂ) • O) π).re / kappa d m := by
  have hd : 0 < d := Fin.pos x
  have hτ := trace_re_nonneg O hO
  have hpos : 0 < 1 + t * O.trace.re := by positivity
  have hκ := kappa_pos d m hd
  have h := haar_born d m _ (sigma_density ρ O hρ hO t ht) μH hH x
  simp_rw [bornProb_smul, bornProb_add_smul, mul_pow] at h
  rw [integral_const_mul] at h
  unfold zeta at h
  simp_rw [permTrace_smul] at h
  rw [← Finset.mul_sum, ← Complex.ofReal_pow, mul_left_comm, Complex.re_ofReal_mul] at h
  have hc : (0 : ℝ) < ((1 + t * O.trace.re)⁻¹) ^ m := by positivity
  rw [mul_div_assoc] at h
  exact mul_left_cancel₀ hc.ne' h

end S1Aux
namespace S1Aux

lemma hasDerivAt_LHS {d : ℕ} (m : ℕ) (hm : 1 ≤ m) (ρ O : Matrix (Fin d) (Fin d) ℂ)
    (μH : Measure (U d)) [IsFiniteMeasure μH] (x : Fin d) :
    HasDerivAt (fun t : ℝ => ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ m ∂μH)
      ((m : ℝ) * ∫ V, bornProb O V x * bornProb ρ V x ^ (m - 1) ∂μH) 0 := by
  have hcont : ∀ i : ℕ, Continuous (fun V : U d =>
      bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ)) := fun i =>
    (((continuous_bornProb O x).pow i).mul ((continuous_bornProb ρ x).pow (m - i))).mul
      continuous_const
  have hint : ∀ i : ℕ, Integrable (fun V : U d =>
      bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ)) μH := fun i =>
    (hcont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun : (fun t : ℝ => ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ m ∂μH) =
      fun t => ∑ i ∈ Finset.range (m + 1), t ^ i *
        ∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH := by
    funext t
    have : ∀ V : U d, (bornProb ρ V x + t * bornProb O V x) ^ m =
        ∑ i ∈ Finset.range (m + 1), t ^ i *
          (bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ)) := by
      intro V
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    simp_rw [this]
    rw [integral_finset_sum _ (fun i _ => (hint i).const_mul _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range (m + 1), t ^ i *
        ∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH)
      (∑ i ∈ Finset.range (m + 1), ((i : ℝ) * (0 : ℝ) ^ (i - 1)) *
        ∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH) 0 := by
    exact HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun i _ =>
      (hasDerivAt_pow i (0 : ℝ)).mul_const
        (∫ V, bornProb O V x ^ i * bornProb ρ V x ^ (m - i) * (m.choose i : ℝ) ∂μH))
  convert hd using 1
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul, pow_one, Nat.choose_one_right]
    rw [← integral_const_mul]
    congr 1
    funext V
    ring
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · have : i = 0 := by omega
      subst this; simp
    · have : (0 : ℝ) ^ (i - 1) = 0 := zero_pow (by omega)
      rw [this]; simp
  · intro h; simp at h; omega

lemma hasDerivAt_affine_prod {m : ℕ} (a b : Fin m → ℂ) :
    HasDerivAt (fun t : ℝ => ∏ l, (a l + (t : ℂ) * b l))
      (∑ l, (∏ l' ∈ Finset.univ.erase l, a l') * b l) 0 := by
  have hf : ∀ l ∈ (Finset.univ : Finset (Fin m)),
      HasDerivAt (fun t : ℝ => a l + (t : ℂ) * b l) (b l) 0 := by
    intro l _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using (h1.mul_const (b l)).const_add (a l)
  have := HasDerivAt.fun_finsetProd hf
  simpa [smul_eq_mul] using this

end S1Aux
namespace S1Aux

lemma pt_update_sum {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (ρ O : Matrix ι ι ℂ)
    (π : Equiv.Perm (Fin m)) :
    ∑ j : Fin m, S3Aux.pt (Function.update (fun _ => ρ) j O) π =
      ∑ i : Fin m → ι, ∑ l : Fin m,
        (∏ l' ∈ Finset.univ.erase l, ρ (i (π l')) (i l')) * O (i (π l)) (i l) := by
  unfold S3Aux.pt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun l' hl' => ?_)
  have hne : π l' ≠ π l := fun h => (Finset.ne_of_mem_erase hl') (π.injective h)
  rw [Function.update_of_ne hne]

lemma pt_comp_conj {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (A : Fin m → Matrix ι ι ℂ)
    (g π : Equiv.Perm (Fin m)) :
    S3Aux.pt (A ∘ g) (g⁻¹ * π * g) = S3Aux.pt A π := by
  unfold S3Aux.pt
  let e : (Fin m → ι) ≃ (Fin m → ι) :=
    { toFun := fun i => i ∘ g
      invFun := fun i => i ∘ g.symm
      left_inv := fun i => by funext x; simp
      right_inv := fun i => by funext x; simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have := Equiv.prod_comp g (fun l => A (π l) (i (π l)) (i l))
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this ⊢
  exact this

lemma rhoThenObs_eq_comp {ι : Type} {k : ℕ} (ρ O : Matrix ι ι ℂ) (j : Fin (k + 1)) :
    rhoThenObs (k := k) ρ O =
      (Function.update (fun _ => ρ) j O) ∘ (Equiv.swap j (Fin.last k)) := by
  funext l
  simp only [rhoThenObs, Function.comp_apply]
  by_cases hl : l = Fin.last k
  · subst hl
    rw [Equiv.swap_apply_right, Function.update_self]
    simp
  · have hlt : (l : ℕ) < k := by
      have := l.isLt
      have h2 : (l : ℕ) ≠ k := fun h => hl (Fin.ext (by simp [h]))
      omega
    rw [if_pos hlt]
    by_cases hj : l = j
    · subst hj
      rw [Equiv.swap_apply_left, Function.update_of_ne (fun h => hl h.symm)]
    · rw [Equiv.swap_apply_of_ne_of_ne hj hl, Function.update_of_ne hj]

lemma sum_pt_update {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (ρ O : Matrix ι ι ℂ)
    (j : Fin (k + 1)) :
    ∑ π : Equiv.Perm (Fin (k + 1)), S3Aux.pt (Function.update (fun _ => ρ) j O) π =
      ∑ π : Equiv.Perm (Fin (k + 1)), S3Aux.pt (rhoThenObs (k := k) ρ O) π := by
  rw [rhoThenObs_eq_comp ρ O j]
  have key : ∀ π : Equiv.Perm (Fin (k + 1)),
      S3Aux.pt ((Function.update (fun _ => ρ) j O) ∘ (Equiv.swap j (Fin.last k))) π =
        S3Aux.pt (Function.update (fun _ => ρ) j O)
          (Equiv.swap j (Fin.last k) * π * (Equiv.swap j (Fin.last k))⁻¹) := by
    intro π
    have := pt_comp_conj (Function.update (fun _ => ρ) j O) (Equiv.swap j (Fin.last k))
      (Equiv.swap j (Fin.last k) * π * (Equiv.swap j (Fin.last k))⁻¹)
    rwa [show (Equiv.swap j (Fin.last k))⁻¹ * (Equiv.swap j (Fin.last k) * π *
      (Equiv.swap j (Fin.last k))⁻¹) * (Equiv.swap j (Fin.last k)) = π by group] at this
  simp_rw [key]
  exact (Equiv.sum_comp (MulAut.conj (Equiv.swap j (Fin.last k))).toEquiv
    (fun π => S3Aux.pt (Function.update (fun _ => ρ) j O) π)).symm

lemma hasDerivAt_RHS {d m : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt (fun t : ℝ => ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        permTrace (fun _ => ρ + (t : ℂ) • O) π).re)
      (((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), ∑ j : Fin m,
        S3Aux.pt (Function.update (fun _ => ρ) j O) π).re) 0 := by
  have h1 : ∀ (t : ℝ) (π : Equiv.Perm (Fin m)), permTrace (fun _ => ρ + (t : ℂ) • O) π =
      ∑ i : Fin m → Fin d, ∏ l, (ρ (i (π l)) (i l) + (t : ℂ) * O (i (π l)) (i l)) := by
    intro t π
    rw [S3Aux.permTrace_eq_pt]
    unfold S3Aux.pt
    simp [Matrix.add_apply, Matrix.smul_apply]
  have hfun : (fun t : ℝ => ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        permTrace (fun _ => ρ + (t : ℂ) • O) π)) =
      fun t : ℝ => (m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        ∑ i : Fin m → Fin d, ∏ l, (ρ (i (π l)) (i l) + (t : ℂ) * O (i (π l)) (i l)) := by
    funext t; simp_rw [h1]
  have hd : HasDerivAt (fun t : ℝ => (m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m),
        ∑ i : Fin m → Fin d, ∏ l, (ρ (i (π l)) (i l) + (t : ℂ) * O (i (π l)) (i l)))
      ((m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), ∑ i : Fin m → Fin d,
        ∑ l, (∏ l' ∈ Finset.univ.erase l, ρ (i (π l')) (i l')) * O (i (π l)) (i l)) 0 :=
    (HasDerivAt.fun_sum fun π _ => HasDerivAt.fun_sum fun i _ =>
      hasDerivAt_affine_prod _ _).const_mul _
  rw [← hfun] at hd
  simp_rw [← pt_update_sum] at hd
  have h2 := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd
  simpa only [Function.comp_def, Complex.reCLM_apply] using h2

lemma haar_mixed {d k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (hO : O.PosSemidef) (μH : Measure (U d)) (hH : IsHaarProb μH) (x : Fin d) :
    ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH = xi ρ O k / kappa d (k + 1) := by
  have hd : 0 < d := Fin.pos x
  have hκ := kappa_pos d (k + 1) hd
  haveI := hH.1
  have hL := hasDerivAt_LHS (k + 1) (by omega) ρ O μH x
  have hR := (hasDerivAt_RHS (m := k + 1) ρ O).div_const (kappa d (k + 1))
  have h1 : HasDerivWithinAt (fun t : ℝ => ∫ V, (bornProb ρ V x + t * bornProb O V x) ^ (k + 1) ∂μH)
      ((((k + 1).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (k + 1)), ∑ j : Fin (k + 1),
        S3Aux.pt (Function.update (fun _ => ρ) j O) π).re / kappa d (k + 1)) (Set.Ici 0) 0 := by
    refine hR.hasDerivWithinAt.congr (fun t ht => ?_) ?_
    · exact haar_mixed_t (k + 1) ρ O hρ hO μH hH x t ht
    · exact haar_mixed_t (k + 1) ρ O hρ hO μH hH x 0 le_rfl
  have heq := (uniqueDiffOn_Ici (0 : ℝ) 0 (Set.mem_Ici.mpr le_rfl)).eq_deriv _ hL.hasDerivWithinAt h1
  have hsym : ∑ π : Equiv.Perm (Fin (k + 1)), ∑ j : Fin (k + 1),
      S3Aux.pt (Function.update (fun _ => ρ) j O) π =
      ((k + 1 : ℕ) : ℂ) * ∑ π : Equiv.Perm (Fin (k + 1)), permTrace (rhoThenObs (k := k) ρ O) π := by
    rw [Finset.sum_comm]
    simp_rw [sum_pt_update ρ O, S3Aux.permTrace_eq_pt]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsym, mul_left_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at heq
  have hxi : xi ρ O k = (((k + 1).factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (k + 1)), permTrace (rhoThenObs (k := k) ρ O) π).re := rfl
  rw [← hxi] at heq
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel] at heq
  have : ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH = xi ρ O k / kappa d (k + 1) := by
    have h2 : ((k + 1 : ℕ) : ℝ) * ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂μH =
        ((k + 1 : ℕ) : ℝ) * (xi ρ O k / kappa d (k + 1)) := by
      rw [mul_div_assoc] at heq
      exact_mod_cast heq
    exact mul_left_cancel₀ hk1 h2
  exact this

end S1Aux
namespace S1Aux

lemma born_prod_eq {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (V : U d) (x : Fin d) :
    ∏ j, bornProb (A j) V x = (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)).re := by
  have h0 : ((∏ j, bornProb (A j) V x : ℝ) : ℂ) =
      ∏ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) x x := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun j _ => born_ofReal (A j) (hA j) V x)
  have h1 : ∏ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
      ∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
        (∏ j, A j (a j) (b j)) *
          tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b) := by
    have hz : ∀ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) x x =
        ∑ l, ∑ m', (V : Matrix (Fin d) (Fin d) ℂ) x l * A j l m' *
          star ((V : Matrix (Fin d) (Fin d) ℂ) x m') := by
      intro j
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hz]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold tensorMoment
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  calc ∏ j, bornProb (A j) V x = (((∏ j, bornProb (A j) V x : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
    _ = _ := by rw [h0, h1]

lemma integral_born_prod {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (ν : Measure (U d)) [IsFiniteMeasure ν] (x : Fin d) :
    ∫ V, ∏ j, bornProb (A j) V x ∂ν = (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
      (∏ j, A j (a j) (b j)) * momentOp ν m (fun _ => x, fun _ => x) (a, b)).re := by
  simp_rw [born_prod_eq A hA _ x]
  have hcont : ∀ a b : Fin m → Fin d, Continuous (fun V : U d =>
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) := by
    intro a b
    refine continuous_const.mul ?_
    unfold tensorMoment
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : ∀ a b : Fin m → Fin d, Integrable (fun V : U d =>
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (fun _ => x, fun _ => x) (a, b)) ν :=
    fun a b => (hcont a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_re (integrable_finset_sum _ fun a _ =>
    integrable_finset_sum _ fun b _ => hint a b)).trans ?_
  show Complex.re _ = Complex.re _
  congr 1
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, integral_tensorMoment_entry]

lemma psd_pair_nonneg' {d k : ℕ} (A : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).PosSemidef)
    (X : Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ)
    (hX : X.PosSemidef) (c : Fin k → Fin d) :
    0 ≤ (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, A j (a j) (b j)) * X (a, c) (b, c)).re := by
  choose B hB using fun j => psd_factor (A j) (hA j)
  set v : (Fin k → Fin d) → (Fin k → Fin d) → ℂ := fun m a => ∏ j, B j (m j) (a j) with hv
  have hR : ∀ a b : Fin k → Fin d, (∏ j, A j (a j) (b j)) =
      ∑ m : Fin k → Fin d, (starRingEnd ℂ) (v m a) * v m b := by
    intro a b
    have : ∀ j, A j (a j) (b j) = ∑ l, (starRingEnd ℂ) (B j l (a j)) * B j l (b j) := by
      intro j; rw [hB j, Matrix.mul_apply]; simp [Matrix.conjTranspose_apply]
    simp_rw [this]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hv]; dsimp only
    rw [map_prod, ← Finset.prod_mul_distrib]
  have hY := hX.submatrix (fun a : Fin k → Fin d => (a, c))
  have hterm : ∀ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) =
        ∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d,
          (starRingEnd ℂ) (v m a) * v m b * X (a, c) (b, c) := by
    intro m
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [Complex.star_def]
    ring
  have hsum : (∑ a : Fin k → Fin d, ∑ b : Fin k → Fin d, (∏ j, A j (a j) (b j)) * X (a, c) (b, c)) =
      ∑ m : Fin k → Fin d,
        star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) := by
    simp_rw [hterm, hR, Finset.sum_mul]
    conv_lhs => enter [2, a]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hsum]
  have : 0 ≤ ∑ m : Fin k → Fin d,
      star (v m) ⬝ᵥ ((X.submatrix (fun a : Fin k → Fin d => (a, c)) (fun a => (a, c))) *ᵥ v m) :=
    Finset.sum_nonneg (fun m _ => hY.dotProduct_mulVec_nonneg (v m))
  exact (Complex.le_def.mp this).1

lemma approx_born_prod {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).PosSemidef)
    (μH ν : Measure (U d)) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν m mu) (x : Fin d) :
    (1 - mu) * ∫ V, ∏ j, bornProb (A j) V x ∂μH ≤ ∫ V, ∏ j, bornProb (A j) V x ∂ν ∧
      ∫ V, ∏ j, bornProb (A j) V x ∂ν ≤ (1 + mu) * ∫ V, ∏ j, bornProb (A j) V x ∂μH := by
  haveI := hν.1; haveI := hH.1
  have hAH : ∀ j, (A j).IsHermitian := fun j => (hA j).1
  rw [integral_born_prod A hAH ν x, integral_born_prod A hAH μH x]
  have h1 := psd_pair_nonneg' A hA _ hν.2.1 (fun _ => x)
  have h2 := psd_pair_nonneg' A hA _ hν.2.2 (fun _ => x)
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiTwirl, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re] at h1 h2
  have e1 : (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
      (((1 - mu : ℝ) : ℂ) * momentOp μH m (fun _ => x, fun _ => x) (a, b))).re =
      (1 - mu) * (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
        momentOp μH m (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  have e2 : (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
      (((1 + mu : ℝ) : ℂ) * momentOp μH m (fun _ => x, fun _ => x) (a, b))).re =
      (1 + mu) * (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j, A j (a j) (b j)) *
        momentOp μH m (fun _ => x, fun _ => x) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> linarith

lemma prod_rhoThenObs {d k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (V : U d) (x : Fin d) :
    ∏ j : Fin (k + 1), bornProb (rhoThenObs (k := k) ρ O j) V x =
      bornProb O V x * bornProb ρ V x ^ k := by
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ j : Fin k, rhoThenObs (k := k) ρ O (Fin.castSucc j) = ρ := by
    intro j; simp [rhoThenObs]
  have h2 : rhoThenObs (k := k) ρ O (Fin.last k) = O := by simp [rhoThenObs]
  simp only [h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma sum_prod_const {d NM : ℕ} (P : Fin d → ℝ) (hP : ∑ y, P y = 1) (S : Finset (Fin NM))
    (x : Fin d) :
    ∑ b : Fin NM → Fin d, (∏ i, P (b i)) * (if ∀ i ∈ S, b i = x then (1:ℝ) else 0) =
      P x ^ S.card := by
  have h0 : ∀ b : Fin NM → Fin d, (if ∀ i ∈ S, b i = x then (1:ℝ) else 0) =
      ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) := by
    intro b
    rw [Finset.prod_boole]
    by_cases h : ∀ i ∈ S, b i = x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  simp_rw [h0]
  have h1 : ∀ b : Fin NM → Fin d, (∏ i, P (b i)) * ∏ i ∈ S, (if b i = x then (1:ℝ) else 0) =
      ∏ i, (P (b i) * (if i ∈ S then (if b i = x then (1:ℝ) else 0) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i y => P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1))]
  have h2 : ∀ i, ∑ y, P y * (if i ∈ S then (if y = x then (1:ℝ) else 0) else 1) =
      if i ∈ S then P x else 1 := by
    intro i
    split_ifs with hi
    · simp
    · simp [hP]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma expect_setting_gen {d NM : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : U d → (Fin NM → Fin d) → ℝ)
    (hf : ∀ b, Continuous (fun V => f V b)) :
    expect (cbneSetting ν ρ NM) (fun x => f x.1 x.2) =
      ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ∂ν := by
  have hcontP : ∀ b : Fin NM → Fin d, Continuous (fun V : U d => ∏ i, bornProb ρ V (b i)) :=
    fun b => continuous_finset_prod _ fun i _ => continuous_bornProb ρ (b i)
  have hintP : ∀ b : Fin NM → Fin d, Integrable (fun V : U d => ∏ i, bornProb ρ V (b i)) ν :=
    fun b => (hcontP b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintF : ∀ b : Fin NM → Fin d,
      Integrable (fun V : U d => (∏ i, bornProb ρ V (b i)) * f V b) ν :=
    fun b => ((hcontP b).mul (hf b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ (b : Fin NM → Fin d) (V : U d), 0 ≤ ∏ i, bornProb ρ V (b i) :=
    fun b V => Finset.prod_nonneg fun i _ => bornProb_nonneg ρ hρ V (b i)
  haveI : ∀ b : Fin NM → Fin d,
      IsFiniteMeasure (ν.withDensity fun V => ENNReal.ofReal (∏ i, bornProb ρ V (b i))) :=
    fun b => isFiniteMeasure_withDensity_ofReal (hintP b).2
  have hmeas : Measurable (fun x : U d × (Fin NM → Fin d) => f x.1 x.2) :=
    measurable_from_prod_countable_left (fun b => (hf b).measurable)
  have hmeasP : ∀ b : Fin NM → Fin d,
      Measurable (fun V : U d => (∏ i, bornProb ρ V (b i)).toNNReal) :=
    fun b => (hcontP b).measurable.real_toNNReal
  unfold expect cbneSetting settingLaw
  rw [integral_finsetSum_measure]
  · rw [integral_finset_sum _ (fun b _ => hintF b)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_map (show Measurable (fun V : U d => (V, b)) from
      measurable_id.prodMk measurable_const).aemeasurable hmeas.aestronglyMeasurable]
    dsimp only
    have := integral_withDensity_eq_integral_smul (hmeasP b) (fun V => f V b) (μ := ν)
    simp only [ENNReal.ofReal] at this ⊢
    rw [this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hnn b V)]
  · intro b _
    rw [integrable_map_measure hmeas.aestronglyMeasurable (show Measurable (fun V : U d => (V, b))
      from measurable_id.prodMk measurable_const).aemeasurable]
    exact ((hf b).comp continuous_id).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end S1Aux

namespace S3Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : (U * diagonal v * star U) ^ c = U * diagonal (fun i => v i ^ c) * star U := by
  induction c with
  | zero =>
    simp only [pow_zero]
    rw [show (diagonal fun _ : ι => (1 : ℂ)) = 1 from diagonal_one, Matrix.mul_one, hU']
  | succ c ih =>
    rw [pow_succ, ih]
    have : U * diagonal (fun i => v i ^ c) * star U * (U * diagonal v * star U) =
        U * (diagonal (fun i => v i ^ c) * (star U * U) * diagonal v) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [pow_succ]

lemma tr_conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : ((U * diagonal v * star U) ^ c).trace = ∑ i, v i ^ c := by
  rw [conj_pow U hU hU', Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]


lemma moment_abs_le (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) (e : ℕ) (he : 1 ≤ e) :
    |moment ρ e| ≤ 1 := by
  have hH := hρ.1.1
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : ρ = U * diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hρ.1.eigenvalues_nonneg i
  have hlsum : ∑ i, lam i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hl1 : ∀ i, lam i ≤ 1 := fun i => by
    rw [← hlsum]; exact Finset.single_le_sum (fun j _ => hl0 j) (Finset.mem_univ i)
  clear_value U lam
  subst hspec
  unfold moment
  rw [tr_conj_pow U hU1 hU2]
  have : ∑ i, ((lam i : ℂ)) ^ e = ((∑ i, lam i ^ e : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re, abs_of_nonneg (Finset.sum_nonneg (fun i _ => pow_nonneg (hl0 i) _)),
    ← hlsum]
  exact Finset.sum_le_sum (fun i _ => pow_le_of_le_one (hl0 i) (hl1 i) (by omega))

end S3Aux

namespace TS1Aux

lemma tensorMoment_snoc_sum {d m : ℕ} (V : U d) (x0 : Fin d) (p q : MIdx d m) :
    tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) p q =
      ∑ j : Fin d, tensorMoment (m + 1) (V : Matrix (Fin d) (Fin d) ℂ)
        (Fin.snoc p.1 x0, Fin.snoc p.2 x0) (Fin.snoc q.1 j, Fin.snoc q.2 j) := by
  have hrow : ∑ j : Fin d, (V : Matrix (Fin d) (Fin d) ℂ) x0 j *
      star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp V.2
    have := congrFun (congrFun h x0) x0
    simpa [Matrix.mul_apply, Matrix.star_apply] using this
  unfold tensorMoment
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have : ∀ j : Fin d, (∏ a : Fin m, (V : Matrix (Fin d) (Fin d) ℂ) (p.1 a) (q.1 a)) *
        (V : Matrix (Fin d) (Fin d) ℂ) x0 j *
      ((∏ b : Fin m, star ((V : Matrix (Fin d) (Fin d) ℂ) (p.2 b) (q.2 b))) *
        star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j)) =
      ((∏ a : Fin m, (V : Matrix (Fin d) (Fin d) ℂ) (p.1 a) (q.1 a)) *
        (∏ b : Fin m, star ((V : Matrix (Fin d) (Fin d) ℂ) (p.2 b) (q.2 b)))) *
        ((V : Matrix (Fin d) (Fin d) ℂ) x0 j * star ((V : Matrix (Fin d) (Fin d) ℂ) x0 j)) := by
    intro j; ring
  simp_rw [this]
  rw [← Finset.mul_sum, hrow, mul_one]

lemma continuous_tensorMoment_entry {d m : ℕ} (p q : MIdx d m) :
    Continuous (fun V : U d => tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) p q) := by
  unfold tensorMoment
  refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
    (continuous_finset_prod _ fun b _ => ?_)
  · exact continuous_subtype_val.matrix_elem _ _
  · exact (continuous_subtype_val.matrix_elem _ _).star


lemma momentOp_snoc {d m : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (x0 : Fin d)
    (p q : MIdx d m) :
    momentOp ν m p q = ∑ j : Fin d, momentOp ν (m + 1)
      (Fin.snoc p.1 x0, Fin.snoc p.2 x0) (Fin.snoc q.1 j, Fin.snoc q.2 j) := by
  rw [← S1Aux.integral_tensorMoment_entry ν m p q]
  simp_rw [tensorMoment_snoc_sum _ x0 p q]
  rw [integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [S1Aux.integral_tensorMoment_entry]

/-- Index map used to contract one tensor factor of the Choi matrix. -/
def snocIdx {d m : ℕ} (x0 j : Fin d) :
    (Fin m → Fin d) × (Fin m → Fin d) → (Fin (m + 1) → Fin d) × (Fin (m + 1) → Fin d) :=
  fun y => (Fin.snoc y.1 j, Fin.snoc y.2 x0)

lemma choiTwirl_snoc {d m : ℕ} (ν : Measure (U d)) [IsFiniteMeasure ν] (x0 : Fin d) :
    choiTwirl ν m = ∑ j : Fin d, (choiTwirl ν (m + 1)).submatrix (snocIdx x0 j) (snocIdx x0 j) := by
  funext y z
  rw [Matrix.sum_apply]
  simp only [choiTwirl, Matrix.submatrix_apply, snocIdx]
  rw [momentOp_snoc ν x0]

lemma psd_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : κ → Matrix ι ι ℂ)
    (hA : ∀ j, (A j).PosSemidef) : (∑ j, A j).PosSemidef := by
  classical
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hA a).add ih

lemma approx_design_succ {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ]
    (m : ℕ) (mu : ℝ) (h : IsApproxDesign μ ν (m + 1) mu) : IsApproxDesign μ ν m mu := by
  haveI := h.1
  set x0 : Fin d := ⟨0, hd⟩
  refine ⟨h.1, ?_, ?_⟩
  · have heq : choiTwirl ν m - ((1 - mu : ℝ) : ℂ) • choiTwirl μ m =
        ∑ j : Fin d, (choiTwirl ν (m + 1) - ((1 - mu : ℝ) : ℂ) • choiTwirl μ (m + 1)).submatrix
          (snocIdx x0 j) (snocIdx x0 j) := by
      rw [choiTwirl_snoc ν x0, choiTwirl_snoc μ x0, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [heq]
    exact psd_sum _ (fun j => h.2.1.submatrix _)
  · have heq : ((1 + mu : ℝ) : ℂ) • choiTwirl μ m - choiTwirl ν m =
        ∑ j : Fin d, (((1 + mu : ℝ) : ℂ) • choiTwirl μ (m + 1) - choiTwirl ν (m + 1)).submatrix
          (snocIdx x0 j) (snocIdx x0 j) := by
      rw [choiTwirl_snoc ν x0, choiTwirl_snoc μ x0, Finset.smul_sum, ← Finset.sum_sub_distrib]
      rfl
    rw [heq]
    exact psd_sum _ (fun j => h.2.2.submatrix _)

lemma approx_design_le {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ]
    (k m : ℕ) (mu : ℝ) (hkm : k ≤ m) (h : IsApproxDesign μ ν m mu) : IsApproxDesign μ ν k mu := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih (by omega) (approx_design_succ hd μ ν m mu h)
    · have : k = m + 1 := by omega
      subst this; exact h

lemma abs_prod_moment_le {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ)
    (s : Multiset ℕ) (hs : ∀ c ∈ s, 1 ≤ c) : |(s.map (moment ρ)).prod| ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, abs_mul]
    have h1 : |moment ρ a| ≤ 1 :=
      S3Aux.moment_abs_le ρ hρ a (hs a (Multiset.mem_cons_self a s))
    have h2 : |(s.map (moment ρ)).prod| ≤ 1 :=
      ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc))
    calc |moment ρ a| * |(s.map (moment ρ)).prod| ≤ 1 * 1 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma zeta_abs_le_one {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (k : ℕ) :
    |zeta ρ k| ≤ 1 := by
  rw [S3Aux.zeta_eq ρ hρ k]
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hcw : ∀ π : Equiv.Perm (Fin k), |cycWeight (moment ρ) π| ≤ 1 := by
    intro π
    unfold cycWeight
    rw [hm1, one_pow, mul_one]
    exact abs_prod_moment_le ρ hρ _ (fun c hc => le_trans (by norm_num)
      (Equiv.Perm.two_le_of_mem_cycleType hc))
  have hfac : (0 : ℝ) < k.factorial := by positivity
  rw [abs_mul, abs_inv, abs_of_pos hfac]
  rw [inv_mul_le_iff₀ hfac, mul_one]
  calc |∑ π : Equiv.Perm (Fin k), cycWeight (moment ρ) π|
      ≤ ∑ π : Equiv.Perm (Fin k), |cycWeight (moment ρ) π| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ π : Equiv.Perm (Fin k), (1 : ℝ) := Finset.sum_le_sum (fun π _ => hcw π)
    _ = k.factorial := by simp [Fintype.card_perm]


end TS1Aux
namespace S1Aux

lemma continuous_Gammahat {d NM : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (k : ℕ)
    (b : Fin NM → Fin d) : Continuous (fun V : U d => Gammahat O k V b) := by
  unfold Gammahat
  refine continuous_const.mul (continuous_finset_sum _ fun S _ =>
    continuous_finset_sum _ fun x _ => ?_)
  split_ifs
  · exact continuous_bornProb O x
  · exact continuous_const

lemma expect_Gammahat_eq (n k NM : ℕ) (hk : 1 ≤ k) (hkNM : k ≤ NM)
    (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsDensity ρ) (ν : Measure (U (2 ^ n)))
    [IsFiniteMeasure ν] :
    expect (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) =
      kappa (2 ^ n) (k + 1) / ((2 ^ n : ℕ) : ℝ) *
        ∑ x, ∫ V, bornProb O V x * bornProb ρ V x ^ k ∂ν := by
  have hd : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hC : (0 : ℝ) < (NM.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkNM
  rw [expect_setting_gen ν ρ hρ (fun V b => Gammahat O k V b) (continuous_Gammahat O k)]
  have hpt : ∀ V : U (2 ^ n), ∑ b : Fin NM → Fin (2 ^ n),
      (∏ i, bornProb ρ V (b i)) * Gammahat O k V b =
      kappa (2 ^ n) (k + 1) / ((2 ^ n : ℕ) : ℝ) * ∑ x, bornProb O V x * bornProb ρ V x ^ k := by
    intro V
    unfold Gammahat
    have h1 : ∀ b : Fin NM → Fin (2 ^ n), (∏ i, bornProb ρ V (b i)) *
        (kappa (2 ^ n) (k + 1) / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, ∑ x : Fin (2 ^ n), (if ∀ i ∈ S, b i = x then
            (((V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * O *
              star (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) x x).re else 0)) =
        kappa (2 ^ n) (k + 1) / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ)) *
          ∑ S ∈ kSubsets NM k, ∑ x : Fin (2 ^ n),
            bornProb O V x * ((∏ i, bornProb ρ V (b i)) *
              (if ∀ i ∈ S, b i = x then (1:ℝ) else 0)) := by
      intro b
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun x _ => ?_))
      by_cases h : ∀ i ∈ S, b i = x
      · rw [if_pos h, if_pos h]; unfold bornProb; ring
      · rw [if_neg h, if_neg h]; ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hS : ∀ S ∈ kSubsets NM k, ∑ b : Fin NM → Fin (2 ^ n), ∑ x : Fin (2 ^ n),
        bornProb O V x * ((∏ i, bornProb ρ V (b i)) * (if ∀ i ∈ S, b i = x then (1:ℝ) else 0)) =
          ∑ x, bornProb O V x * bornProb ρ V x ^ k := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.mul_sum, sum_prod_const _ (sum_bornProb ρ hρ V) S x, hcard]
    rw [Finset.sum_congr rfl hS, Finset.sum_const, kSubsets, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_finset_sum _ (fun x _ =>
    (show Continuous (fun V : U (2 ^ n) => bornProb O V x * bornProb ρ V x ^ k) from
      (continuous_bornProb O x).mul ((continuous_bornProb ρ x).pow k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]

end S1Aux

namespace S5Aux

open S1Aux

lemma born_prod_eq_rows {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (V : U d) (c : Fin m → Fin d) :
    ∏ j, bornProb (A j) V (c j) = (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (c, c) (a, b)).re := by
  have h0 : ((∏ j, bornProb (A j) V (c j) : ℝ) : ℂ) =
      ∏ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) (c j) (c j) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl (fun j _ => born_ofReal (A j) (hA j) V (c j))
  have h1 : ∏ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) (c j) (c j) =
      ∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
        (∏ j, A j (a j) (b j)) *
          tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (c, c) (a, b) := by
    have hz : ∀ j, ((V : Matrix (Fin d) (Fin d) ℂ) * A j * star (V : Matrix (Fin d) (Fin d) ℂ)) (c j) (c j) =
        ∑ l, ∑ m', (V : Matrix (Fin d) (Fin d) ℂ) (c j) l * A j l m' *
          star ((V : Matrix (Fin d) (Fin d) ℂ) (c j) m') := by
      intro j
      simp only [Matrix.mul_apply, Matrix.star_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    simp_rw [hz]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold tensorMoment
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  calc ∏ j, bornProb (A j) V (c j) = (((∏ j, bornProb (A j) V (c j) : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
    _ = _ := by rw [h0, h1]

lemma integral_born_prod_rows {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).IsHermitian) (ν : Measure (U d)) [IsFiniteMeasure ν] (c : Fin m → Fin d) :
    ∫ V, ∏ j, bornProb (A j) V (c j) ∂ν = (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d,
      (∏ j, A j (a j) (b j)) * momentOp ν m (c, c) (a, b)).re := by
  simp_rw [born_prod_eq_rows A hA _ c]
  have hcont : ∀ a b : Fin m → Fin d, Continuous (fun V : U d =>
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (c, c) (a, b)) := by
    intro a b
    refine continuous_const.mul ?_
    unfold tensorMoment
    refine Continuous.mul (continuous_finset_prod _ fun a _ => ?_)
      (continuous_finset_prod _ fun b _ => ?_)
    · exact continuous_subtype_val.matrix_elem _ _
    · exact (continuous_subtype_val.matrix_elem _ _).star
  have hint : ∀ a b : Fin m → Fin d, Integrable (fun V : U d =>
      (∏ j, A j (a j) (b j)) *
        tensorMoment m (V : Matrix (Fin d) (Fin d) ℂ) (c, c) (a, b)) ν :=
    fun a b => (hcont a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_re (integrable_finset_sum _ fun a _ =>
    integrable_finset_sum _ fun b _ => hint a b)).trans ?_
  show Complex.re _ = Complex.re _
  congr 1
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_finset_sum _ fun b _ => hint a b]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_const_mul, integral_tensorMoment_entry]

lemma approx_mono_le {d m : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (μH ν : Measure (U d)) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν m mu) (c : Fin m → Fin d) :
    ∫ V, ∏ j, bornProb ρ V (c j) ∂ν ≤ (1 + mu) * ∫ V, ∏ j, bornProb ρ V (c j) ∂μH := by
  haveI := hν.1; haveI := hH.1
  have hAH : ∀ j : Fin m, ((fun _ => ρ) j).IsHermitian := fun j => hρ.1
  have e1 := integral_born_prod_rows (fun _ : Fin m => ρ) hAH ν c
  have e2 := integral_born_prod_rows (fun _ : Fin m => ρ) hAH μH c
  rw [e1, e2]
  have h2 := psd_pair_nonneg' (fun _ : Fin m => ρ) (fun j => hρ) _ hν.2.2 c
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiTwirl, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re] at h2
  have e3 : (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j : Fin m, ρ (a j) (b j)) *
      (((1 + mu : ℝ) : ℂ) * momentOp μH m (c, c) (a, b))).re =
      (1 + mu) * (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j : Fin m, ρ (a j) (b j)) *
        momentOp μH m (c, c) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [e3] at h2
  linarith

lemma continuous_mono {d m : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (c : Fin m → Fin d) :
    Continuous (fun V : U d => ∏ j, bornProb ρ V (c j)) :=
  continuous_finset_prod _ fun j _ => continuous_bornProb ρ (c j)

/-- Two-set collision probability. -/
lemma sum_prod_two {d NM : ℕ} (P : Fin d → ℝ) (hP : ∑ y, P y = 1) (S T : Finset (Fin NM))
    (hS : S.Nonempty) (hT : T.Nonempty) :
    ∑ b : Fin NM → Fin d, (∏ i, P (b i)) *
        ((if AllEqualOn b S then (1:ℝ) else 0) * (if AllEqualOn b T then (1:ℝ) else 0)) =
      if (S ∩ T).Nonempty then ∑ x, P x ^ (S ∪ T).card
      else ∑ x, ∑ y, P x ^ S.card * P y ^ T.card := by
  classical
  split_ifs with hST
  · obtain ⟨i0, hi0⟩ := hST
    have hi0S := (Finset.mem_inter.mp hi0).1
    have hi0T := (Finset.mem_inter.mp hi0).2
    have hind : ∀ b : Fin NM → Fin d,
        (if AllEqualOn b S then (1:ℝ) else 0) * (if AllEqualOn b T then (1:ℝ) else 0) =
          (if AllEqualOn b (S ∪ T) then (1:ℝ) else 0) := by
      intro b
      by_cases h1 : AllEqualOn b S
      · by_cases h2 : AllEqualOn b T
        · have h3 : AllEqualOn b (S ∪ T) := by
            intro i hi j hj
            have key : ∀ l ∈ S ∪ T, b l = b i0 := by
              intro l hl
              rcases Finset.mem_union.mp hl with hl | hl
              · exact h1 l hl i0 hi0S
              · exact h2 l hl i0 hi0T
            rw [key i hi, key j hj]
          rw [if_pos h1, if_pos h2, if_pos h3, one_mul]
        · have h3 : ¬ AllEqualOn b (S ∪ T) := fun h => h2 (fun i hi j hj =>
            h i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj))
          rw [if_pos h1, if_neg h2, if_neg h3, mul_zero]
      · have h3 : ¬ AllEqualOn b (S ∪ T) := fun h => h1 (fun i hi j hj =>
          h i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj))
        rw [if_neg h1, if_neg h3, zero_mul]
    simp_rw [hind]
    exact sum_prod_allEqual P hP (S ∪ T) (hS.mono Finset.subset_union_left)
  · have hdisj : Disjoint S T := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hST
    simp_rw [indicator_allEqual S hS, indicator_allEqual T hT, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have h1 : ∀ b : Fin NM → Fin d, (∏ i, P (b i)) *
        ((∏ i ∈ S, (if b i = x then (1:ℝ) else 0)) * ∏ i ∈ T, (if b i = y then (1:ℝ) else 0)) =
        ∏ i, (P (b i) * ((if i ∈ S then (if b i = x then (1:ℝ) else 0) else 1) *
          (if i ∈ T then (if b i = y then (1:ℝ) else 0) else 1))) := by
      intro b
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite_mem, Finset.univ_inter]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun i z => P z * ((if i ∈ S then (if z = x then (1:ℝ) else 0) else 1) *
      (if i ∈ T then (if z = y then (1:ℝ) else 0) else 1)))]
    have h2 : ∀ i, ∑ z, P z * ((if i ∈ S then (if z = x then (1:ℝ) else 0) else 1) *
        (if i ∈ T then (if z = y then (1:ℝ) else 0) else 1)) =
        (if i ∈ S then P x else 1) * (if i ∈ T then P y else 1) := by
      intro i
      by_cases hiS : i ∈ S
      · have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hiS
        simp [hiS, hiT]
      · by_cases hiT : i ∈ T
        · simp [hiS, hiT]
        · simp [hiS, hiT, hP]
    simp_rw [h2]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end S5Aux
namespace S5Aux

open S1Aux

lemma mu_nonneg {d : ℕ} (μH ν : Measure (U d)) (m : ℕ) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν m mu) (hd : 0 < d) : 0 ≤ mu := by
  haveI := hν.1; haveI := hH.1
  have h0 : IsApproxDesign μH ν 0 mu := TS1Aux.approx_design_le hd μH ν 0 m mu (Nat.zero_le _) hν
  have hmo : ∀ (μ : Measure (U d)) [IsProbabilityMeasure μ] (p q : MIdx d 0),
      momentOp μ 0 p q = 1 := by
    intro μ _ p q
    rw [← integral_tensorMoment_entry μ 0 p q]
    simp [tensorMoment]
  set y0 : (Fin 0 → Fin d) × (Fin 0 → Fin d) := (Fin.elim0, Fin.elim0)
  have hdiag := h0.2.1.diag_nonneg (i := y0)
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiTwirl, hmo, smul_eq_mul, mul_one] at hdiag
  have := (Complex.le_def.mp hdiag).1
  simp at this
  linarith

end S5Aux
namespace S12Aux

open S1Aux S5Aux

lemma bornProb_nonneg_psd {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.PosSemidef) (V : U d)
    (x : Fin d) : 0 ≤ bornProb O V x := by
  unfold bornProb
  have hpsd : ((V : Matrix (Fin d) (Fin d) ℂ) * O * star (V : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]; exact hO.mul_mul_conjTranspose_same _
  exact (Complex.le_def.mp (hpsd.diag_nonneg (i := x))).1

lemma approx_mono_le_fam {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ j, (A j).PosSemidef) (μH ν : Measure (U d)) (mu : ℝ) (hH : IsHaarProb μH)
    (hν : IsApproxDesign μH ν m mu) (c : Fin m → Fin d) :
    ∫ V, ∏ j, bornProb (A j) V (c j) ∂ν ≤ (1 + mu) * ∫ V, ∏ j, bornProb (A j) V (c j) ∂μH := by
  haveI := hν.1; haveI := hH.1
  have hAH : ∀ j : Fin m, (A j).IsHermitian := fun j => (hA j).1
  rw [integral_born_prod_rows A hAH ν c, integral_born_prod_rows A hAH μH c]
  have h2 := psd_pair_nonneg' A hA _ hν.2.2 c
  simp only [Matrix.sub_apply, Matrix.smul_apply, choiTwirl, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re] at h2
  have e3 : (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j : Fin m, A j (a j) (b j)) *
      (((1 + mu : ℝ) : ℂ) * momentOp μH m (c, c) (a, b))).re =
      (1 + mu) * (∑ a : Fin m → Fin d, ∑ b : Fin m → Fin d, (∏ j : Fin m, A j (a j) (b j)) *
        momentOp μH m (c, c) (a, b)).re := by
    rw [← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  rw [e3] at h2
  linarith

/-- Two-set collision probability with prescribed values. -/
lemma sum_prod_two_vals {d NM : ℕ} (P : Fin d → ℝ) (hP : ∑ y, P y = 1) (S T : Finset (Fin NM))
    (x y : Fin d) :
    ∑ b : Fin NM → Fin d, (∏ i, P (b i)) *
        ((if ∀ i ∈ S, b i = x then (1:ℝ) else 0) * (if ∀ i ∈ T, b i = y then (1:ℝ) else 0)) =
      if (S ∩ T).Nonempty then (if x = y then P x ^ (S ∪ T).card else 0)
      else P x ^ S.card * P y ^ T.card := by
  classical
  have h0 : ∀ (b : Fin NM → Fin d) (R : Finset (Fin NM)) (z : Fin d),
      (if ∀ i ∈ R, b i = z then (1:ℝ) else 0) = ∏ i ∈ R, (if b i = z then (1:ℝ) else 0) := by
    intro b R z
    rw [Finset.prod_boole]
    by_cases h : ∀ i ∈ R, b i = z
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  simp_rw [h0]
  have h1 : ∀ b : Fin NM → Fin d, (∏ i, P (b i)) *
      ((∏ i ∈ S, (if b i = x then (1:ℝ) else 0)) * ∏ i ∈ T, (if b i = y then (1:ℝ) else 0)) =
      ∏ i, (P (b i) * ((if i ∈ S then (if b i = x then (1:ℝ) else 0) else 1) *
        (if i ∈ T then (if b i = y then (1:ℝ) else 0) else 1))) := by
    intro b
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i z => P z * ((if i ∈ S then (if z = x then (1:ℝ) else 0) else 1) *
    (if i ∈ T then (if z = y then (1:ℝ) else 0) else 1)))]
  have h2 : ∀ i, ∑ z, P z * ((if i ∈ S then (if z = x then (1:ℝ) else 0) else 1) *
      (if i ∈ T then (if z = y then (1:ℝ) else 0) else 1)) =
      if i ∈ S then (if i ∈ T then (if x = y then P x else 0) else P x)
      else (if i ∈ T then P y else 1) := by
    intro i
    by_cases hiS : i ∈ S
    · by_cases hiT : i ∈ T
      · by_cases hxy : x = y
        · subst hxy; simp [hiS, hiT]
        · simp [hiS, hiT, hxy]
          intro h; exact absurd h.symm hxy
      · simp [hiS, hiT]
    · by_cases hiT : i ∈ T
      · simp [hiS, hiT]
      · simp [hiS, hiT, hP]
  simp_rw [h2]
  by_cases hST : (S ∩ T).Nonempty
  · rw [if_pos hST]
    by_cases hxy : x = y
    · have : ∀ i, (if i ∈ S then (if i ∈ T then (if x = y then P x else 0) else P x)
          else (if i ∈ T then P y else 1)) = if i ∈ S ∪ T then P x else 1 := by
        intro i
        rw [← hxy]
        by_cases hiS : i ∈ S
        · have hU : i ∈ S ∪ T := Finset.mem_union_left _ hiS
          by_cases hiT : i ∈ T
          · simp only [hiS, hiT, hU, if_true]
          · simp only [hiS, hiT, hU, if_true, if_false]
        · by_cases hiT : i ∈ T
          · have hU : i ∈ S ∪ T := Finset.mem_union_right _ hiT
            simp only [hiS, hiT, hU, if_true, if_false]
          · have hU : i ∉ S ∪ T := by
              intro h; rcases Finset.mem_union.mp h with h | h
              · exact hiS h
              · exact hiT h
            simp only [hiS, hiT, hU, if_false]
      refine (Finset.prod_congr rfl (fun i _ => this i)).trans ?_
      rw [if_pos hxy, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    · simp only [hxy, if_false]
      obtain ⟨i0, hi0⟩ := hST
      exact Finset.prod_eq_zero (Finset.mem_univ i0)
        (by simp only [(Finset.mem_inter.mp hi0).1, (Finset.mem_inter.mp hi0).2, if_true])
  · rw [if_neg hST]
    have hdisj : ∀ i, ¬ (i ∈ S ∧ i ∈ T) := fun i h => hST ⟨i, Finset.mem_inter.mpr h⟩
    have : ∀ i, (if i ∈ S then (if i ∈ T then (if x = y then P x else 0) else P x)
        else (if i ∈ T then P y else 1)) = (if i ∈ S then P x else 1) * (if i ∈ T then P y else 1) := by
      intro i
      by_cases hiS : i ∈ S
      · have hiT : i ∉ T := fun h => hdisj i ⟨hiS, h⟩
        simp only [hiS, hiT, if_true, if_false, mul_one]
      · by_cases hiT : i ∈ T
        · simp only [hiS, hiT, if_true, if_false, one_mul]
        · simp only [hiS, hiT, if_false, one_mul]
    refine (Finset.prod_congr rfl (fun i _ => this i)).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Second-moment weight of a pair of shot sets for `Γ̂`. -/
noncomputable def Hw {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) {NM : ℕ} (S T : Finset (Fin NM))
    (V : U d) : ℝ :=
  if (S ∩ T).Nonempty then ∑ x, bornProb O V x * bornProb O V x * bornProb ρ V x ^ (S ∪ T).card
  else ∑ x, ∑ y, bornProb O V x * bornProb O V y * (bornProb ρ V x ^ S.card * bornProb ρ V y ^ T.card)

lemma continuous_Hw {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) {NM : ℕ} (S T : Finset (Fin NM)) :
    Continuous (fun V : U d => Hw ρ O S T V) := by
  unfold Hw
  split_ifs
  · exact continuous_finset_sum _ fun x _ =>
      ((continuous_bornProb O x).mul (continuous_bornProb O x)).mul ((continuous_bornProb ρ x).pow _)
  · exact continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ =>
      ((continuous_bornProb O x).mul (continuous_bornProb O y)).mul
        (((continuous_bornProb ρ x).pow _).mul ((continuous_bornProb ρ y).pow _))

lemma pointwise_sqG {d NM k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (V : U d) :
    ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * Gammahat O k V b ^ 2 =
      (kappa d (k + 1) / ((d : ℝ) * (NM.choose k : ℝ))) ^ 2 *
        ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, Hw ρ O S T V := by
  set c := kappa d (k + 1) / ((d : ℝ) * (NM.choose k : ℝ)) with hc
  have hG : ∀ b : Fin NM → Fin d, Gammahat O k V b =
      c * ∑ S ∈ kSubsets NM k, ∑ x : Fin d,
        bornProb O V x * (if ∀ i ∈ S, b i = x then (1:ℝ) else 0) := by
    intro b
    unfold Gammahat
    congr 1
    refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun x _ => ?_))
    by_cases h : ∀ i ∈ S, b i = x
    · rw [if_pos h, if_pos h, mul_one]; rfl
    · rw [if_neg h, if_neg h, mul_zero]
  have hG2 : ∀ b : Fin NM → Fin d, Gammahat O k V b ^ 2 =
      c ^ 2 * ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, ∑ x : Fin d, ∑ y : Fin d,
        bornProb O V x * bornProb O V y *
          ((if ∀ i ∈ S, b i = x then (1:ℝ) else 0) * (if ∀ i ∈ T, b i = y then (1:ℝ) else 0)) := by
    intro b
    rw [hG, mul_pow, sq (∑ S ∈ kSubsets NM k, _), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun T _ => ?_))
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
  simp_rw [hG2]
  calc ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) *
        (c ^ 2 * ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, ∑ x : Fin d, ∑ y : Fin d,
          bornProb O V x * bornProb O V y *
            ((if ∀ i ∈ S, b i = x then (1:ℝ) else 0) * (if ∀ i ∈ T, b i = y then (1:ℝ) else 0)))
      = c ^ 2 * ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, ∑ x : Fin d, ∑ y : Fin d,
          bornProb O V x * bornProb O V y * ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) *
            ((if ∀ i ∈ S, b i = x then (1:ℝ) else 0) * (if ∀ i ∈ T, b i = y then (1:ℝ) else 0)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun T _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun b _ => by ring))
    _ = c ^ 2 * ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, Hw ρ O S T V := by
        congr 1
        refine Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun T _ => ?_))
        simp_rw [sum_prod_two_vals _ (sum_bornProb ρ hρ V) S T]
        unfold Hw
        split_ifs with hST
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single x]
          · rw [if_pos rfl]
          · intro y _ hyx; rw [if_neg (fun h => hyx h.symm), mul_zero]
          · intro h; exact absurd (Finset.mem_univ x) h
        · rfl

end S12Aux
namespace S12Aux

open S1Aux S5Aux

lemma rhoThenObs_psd {d k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (hO : O.PosSemidef) (j : Fin (k + 1)) : (rhoThenObs (k := k) ρ O j).PosSemidef := by
  unfold rhoThenObs; split_ifs; exacts [hρ, hO]

lemma mono1 {d : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (V : U d) (x : Fin d) (m : ℕ) :
    bornProb O V x * bornProb O V x * bornProb ρ V x ^ m =
      ∏ j : Fin (m + 2), bornProb (Fin.append (fun _ : Fin m => ρ) (fun _ : Fin 2 => O) j) V
        ((fun _ => x) j) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.prod_const, Fin.prod_univ_two]
  ring

lemma mono2 {d k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (V : U d) (x y : Fin d) :
    bornProb O V x * bornProb O V y * (bornProb ρ V x ^ k * bornProb ρ V y ^ k) =
      ∏ j : Fin ((k + 1) + (k + 1)),
        bornProb (Fin.append (rhoThenObs (k := k) ρ O) (rhoThenObs (k := k) ρ O) j) V
          (Fin.append (fun _ : Fin (k + 1) => x) (fun _ : Fin (k + 1) => y) j) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [prod_rhoThenObs, prod_rhoThenObs]
  ring

lemma Hw_le {d NM k : ℕ} (ρ O : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (hO : O.PosSemidef)
    (μH ν : Measure (U d)) (mu : ℝ) (hH : IsHaarProb μH) (hd : 0 < d)
    (hν : IsApproxDesign μH ν (2 * (k + 1)) mu) (S T : Finset (Fin NM)) (hSc : S.card = k)
    (hTc : T.card = k) :
    ∫ V, Hw ρ O S T V ∂ν ≤ (1 + mu) * ∫ V, Hw ρ O S T V ∂μH := by
  haveI := hν.1; haveI := hH.1
  unfold Hw
  by_cases h : (S ∩ T).Nonempty
  · simp only [if_pos h]
    have hm : (S ∪ T).card + 2 ≤ 2 * (k + 1) := by
      have := Finset.card_union_le S T; omega
    have hdes : IsApproxDesign μH ν ((S ∪ T).card + 2) mu :=
      TS1Aux.approx_design_le hd μH ν _ (2 * (k + 1)) mu hm hν
    have hint1 : ∀ (μ : Measure (U d)) [IsFiniteMeasure μ] (x : Fin d),
        Integrable (fun V : U d => bornProb O V x * bornProb O V x * bornProb ρ V x ^ (S ∪ T).card) μ :=
      fun μ _ x => (show Continuous (fun V : U d =>
          bornProb O V x * bornProb O V x * bornProb ρ V x ^ (S ∪ T).card) from
        ((continuous_bornProb O x).mul (continuous_bornProb O x)).mul
          ((continuous_bornProb ρ x).pow _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finset_sum _ (fun x _ => hint1 ν x),
      integral_finset_sum _ (fun x _ => hint1 μH x), Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    simp_rw [mono1 ρ O _ x]
    refine approx_mono_le_fam _ (fun j => ?_) μH ν mu hH hdes _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hρ.1
    · rw [Fin.append_right]; exact hO
  · simp only [if_neg h]
    rw [hSc, hTc]
    have hdes : IsApproxDesign μH ν ((k + 1) + (k + 1)) mu := by
      rw [← two_mul]; exact hν
    have hint : ∀ (μ : Measure (U d)) [IsFiniteMeasure μ] (x y : Fin d), Integrable (fun V : U d =>
        bornProb O V x * bornProb O V y * (bornProb ρ V x ^ k * bornProb ρ V y ^ k)) μ :=
      fun μ _ x y => (show Continuous (fun V : U d =>
          bornProb O V x * bornProb O V y * (bornProb ρ V x ^ k * bornProb ρ V y ^ k)) from
        ((continuous_bornProb O x).mul (continuous_bornProb O y)).mul
          (((continuous_bornProb ρ x).pow _).mul ((continuous_bornProb ρ y).pow _))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => hint ν x y),
      integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => hint μH x y),
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun x _ => ?_)
    rw [integral_finset_sum _ (fun y _ => hint ν x y), integral_finset_sum _ (fun y _ => hint μH x y),
      Finset.mul_sum]
    refine Finset.sum_le_sum (fun y _ => ?_)
    simp_rw [mono2 (k := k) ρ O _ x y]
    refine approx_mono_le_fam _ (fun j => ?_) μH ν mu hH hdes _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact rhoThenObs_psd ρ O hρ.1 hO i
    · rw [Fin.append_right]; exact rhoThenObs_psd ρ O hρ.1 hO i

lemma var_eq_gen {d NM : ℕ} (ν : Measure (U d)) [IsProbabilityMeasure ν]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensity ρ) (f : U d → (Fin NM → Fin d) → ℝ)
    (hf : ∀ b, Continuous (fun V => f V b)) :
    var (cbneSetting ν ρ NM) (fun x => f x.1 x.2) =
      expect (cbneSetting ν ρ NM) (fun x => f x.1 x.2 ^ 2) -
        (expect (cbneSetting ν ρ NM) (fun x => f x.1 x.2)) ^ 2 := by
  set m := expect (cbneSetting ν ρ NM) (fun x => f x.1 x.2) with hm
  have hvar : var (cbneSetting ν ρ NM) (fun x => f x.1 x.2) =
      expect (cbneSetting ν ρ NM) (fun x => (fun V b => (f V b - m) ^ 2) x.1 x.2) := rfl
  rw [hvar, expect_setting_gen ν ρ hρ (fun V b => (f V b - m) ^ 2)
      (fun b => ((hf b).sub continuous_const).pow 2),
    expect_setting_gen ν ρ hρ (fun V b => f V b ^ 2) (fun b => (hf b).pow 2)]
  have hm' : m = ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ∂ν :=
    expect_setting_gen ν ρ hρ f hf
  have hsum1 : ∀ V : U d, ∑ b : Fin NM → Fin d, ∏ i, bornProb ρ V (b i) = 1 := by
    intro V
    rw [← Fintype.prod_sum (fun (_ : Fin NM) (y : Fin d) => bornProb ρ V y), sum_bornProb ρ hρ V]
    simp
  have hpt : ∀ V : U d, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * (f V b - m) ^ 2 =
      ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ^ 2 -
        2 * m * ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b + m ^ 2 := by
    intro V
    have : ∀ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * (f V b - m) ^ 2 =
        (∏ i, bornProb ρ V (b i)) * f V b ^ 2 - 2 * m * ((∏ i, bornProb ρ V (b i)) * f V b) +
          m ^ 2 * ∏ i, bornProb ρ V (b i) := by intro b; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1,
      mul_one]
  simp_rw [hpt]
  have hc : ∀ (g : U d → (Fin NM → Fin d) → ℝ), (∀ b, Continuous (fun V => g V b)) →
      Integrable (fun V : U d => ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * g V b) ν :=
    fun g hg => (continuous_finset_sum _ fun b _ => (continuous_finset_prod _ fun i _ =>
      continuous_bornProb ρ (b i)).mul (hg b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hA' := hc (fun V b => f V b ^ 2) (fun b => (hf b).pow 2)
  have hB' := hc f hf
  have i1 : ∫ V, (∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ^ 2 -
      2 * m * ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b + m ^ 2) ∂ν =
      ∫ V, (∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ^ 2 -
        2 * m * ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b) ∂ν + ∫ V, m ^ 2 ∂ν :=
    integral_add (hA'.sub (hB'.const_mul (2 * m))) (integrable_const _)
  have i2 : ∫ V, (∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ^ 2 -
        2 * m * ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b) ∂ν =
      ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ^ 2 ∂ν -
        ∫ V, 2 * m * ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ∂ν :=
    integral_sub hA' (hB'.const_mul (2 * m))
  have i3 : ∫ V, 2 * m * ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ∂ν =
      2 * m * ∫ V, ∑ b : Fin NM → Fin d, (∏ i, bornProb ρ V (b i)) * f V b ∂ν :=
    integral_const_mul _ _
  have i4 : ∫ V, m ^ 2 ∂ν = m ^ 2 := by simp
  rw [i1, i2, i3, i4, ← hm']
  ring

end S12Aux

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n NM : ℕ) (ρ O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (μH ν : Measure (U (2 ^ n))) (mu : ℝ),
      IsDensity ρ → O.PosSemidef → IsHaarProb μH → mu ≤ 1 →
      IsApproxDesign μH ν (2 * (k + 1)) mu →
      var (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) ≤
        C * O.trace.re ^ 2 * max (1 / (2 ^ n : ℝ)) ((2 ^ n : ℝ) ^ (k - 1) / (NM : ℝ) ^ k) +
          3 * mu * xi ρ O k ^ 2 := by
  obtain ⟨C9, hC9, hS9⟩ := QNonlinSingle.lemma_S9 k hk
  refine ⟨2 * C9, by positivity, ?_⟩
  intro n NM ρ O μH ν mu hρ hO hH hmu1 hν
  haveI := hν.1; haveI := hH.1
  have hdpos : 0 < 2 ^ n := by positivity
  have hmu0 : 0 ≤ mu := S5Aux.mu_nonneg μH ν _ mu hH hν hdpos
  set mx := max (1 / (2 ^ n : ℝ)) ((2 ^ n : ℝ) ^ (k - 1) / (NM : ℝ) ^ k) with hmx
  have hmx0 : 0 ≤ mx := le_trans (by positivity) (le_max_left _ _)
  have hgF : gFun O = O.trace.re ^ 2 := by unfold gFun; rw [if_pos hO]
  have hGc : ∀ b : Fin NM → Fin (2 ^ n), Continuous (fun V : U (2 ^ n) => Gammahat O k V b) :=
    fun b => S1Aux.continuous_Gammahat O k b
  by_cases hkNM : k ≤ NM
  · have hHdes : IsExactDesign μH μH (2 * (k + 1)) := ⟨hH.1, rfl⟩
    have hHdes1 : IsExactDesign μH μH (k + 1) := ⟨hH.1, rfl⟩
    have hvarH := hS9 n NM ρ O μH μH hρ hO.1 (Or.inl hO) hH hHdes
    have hmeanH := QNonlinSingle.lemma_S8 n k NM (by omega) hkNM ρ O hρ hO.1 μH μH hH hHdes1
    have hdes1 : IsApproxDesign μH ν (k + 1) mu :=
      TS1Aux.approx_design_le hdpos μH ν (k + 1) (2 * (k + 1)) mu (by omega) hν
    have hbias := QNonlinSingle.lemma_S11 n k NM (by omega) hkNM ρ O hρ hO μH ν mu hH hdes1
    rw [S12Aux.var_eq_gen μH ρ hρ _ hGc, hmeanH] at hvarH
    rw [S12Aux.var_eq_gen ν ρ hρ _ hGc]
    set ξ := xi ρ O k with hξ
    set mν := expect (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) with hmν
    set E2ν := expect (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2 ^ 2) with hE2ν
    set E2H := expect (cbneSetting μH ρ NM) (fun x => Gammahat O k x.1 x.2 ^ 2) with hE2H
    have hE2 : E2ν ≤ (1 + mu) * E2H := by
      rw [hE2ν, hE2H,
        S1Aux.expect_setting_gen ν ρ hρ (fun V b => Gammahat O k V b ^ 2) (fun b => (hGc b).pow 2),
        S1Aux.expect_setting_gen μH ρ hρ (fun V b => Gammahat O k V b ^ 2) (fun b => (hGc b).pow 2)]
      simp_rw [S12Aux.pointwise_sqG ρ O hρ]
      rw [integral_const_mul, integral_const_mul]
      have hint : ∀ (μ : Measure (U (2 ^ n))) [IsFiniteMeasure μ] (S T : Finset (Fin NM)),
          Integrable (fun V : U (2 ^ n) => S12Aux.Hw ρ O S T V) μ :=
        fun μ _ S T => (S12Aux.continuous_Hw ρ O S T).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finset_sum _ (fun S _ => integrable_finset_sum _ fun T _ => hint ν S T),
        integral_finset_sum _ (fun S _ => integrable_finset_sum _ fun T _ => hint μH S T)]
      have hsum : ∑ S ∈ kSubsets NM k, ∫ V, ∑ T ∈ kSubsets NM k, S12Aux.Hw ρ O S T V ∂ν ≤
          (1 + mu) * ∑ S ∈ kSubsets NM k, ∫ V, ∑ T ∈ kSubsets NM k, S12Aux.Hw ρ O S T V ∂μH := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun S hS => ?_)
        rw [integral_finset_sum _ (fun T _ => hint ν S T),
          integral_finset_sum _ (fun T _ => hint μH S T), Finset.mul_sum]
        refine Finset.sum_le_sum (fun T hT => ?_)
        exact S12Aux.Hw_le ρ O hρ hO μH ν mu hH hdpos hν S T (Finset.mem_powersetCard.mp hS).2
          (Finset.mem_powersetCard.mp hT).2
      have hc2 : 0 ≤ (kappa (2 ^ n) (k + 1) / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ))) ^ 2 :=
        sq_nonneg _
      calc _ ≤ (kappa (2 ^ n) (k + 1) / (((2 ^ n : ℕ) : ℝ) * (NM.choose k : ℝ))) ^ 2 *
            ((1 + mu) * ∑ S ∈ kSubsets NM k, ∫ V, ∑ T ∈ kSubsets NM k, S12Aux.Hw ρ O S T V ∂μH) :=
            mul_le_mul_of_nonneg_left hsum hc2
        _ = _ := by ring
    have hξ0 : 0 ≤ ξ := by
      rw [← hmeanH, S1Aux.expect_setting_gen μH ρ hρ _ hGc]
      refine integral_nonneg (fun V => Finset.sum_nonneg (fun b _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => S1Aux.bornProb_nonneg ρ hρ V (b i)) ?_))
      unfold Gammahat
      have hκ := S1Aux.kappa_pos (2 ^ n) (k + 1) hdpos
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => Finset.sum_nonneg fun x _ => ?_)
      split_ifs
      · exact S12Aux.bornProb_nonneg_psd O hO V x
      · exact le_refl 0
    have hmνlb : (1 - mu) * ξ ≤ mν := by
      have := neg_abs_le (mν - ξ)
      nlinarith [hbias]
    have hmν2 : ((1 - mu) * ξ) ^ 2 ≤ mν ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) hξ0) hmνlb 2
    have hvarH0 : 0 ≤ E2H - ξ ^ 2 := by
      have h2 : 0 ≤ var (cbneSetting μH ρ NM) (fun x => Gammahat O k x.1 x.2) := by
        unfold var; exact integral_nonneg (fun x => sq_nonneg _)
      rw [S12Aux.var_eq_gen μH ρ hρ _ hGc, hmeanH] at h2
      exact h2
    have hvarH' : E2H - ξ ^ 2 ≤ C9 * O.trace.re ^ 2 * mx := by rw [← hgF]; exact hvarH
    calc E2ν - mν ^ 2 ≤ (1 + mu) * E2H - ((1 - mu) * ξ) ^ 2 := by linarith
      _ = (1 + mu) * (E2H - ξ ^ 2) + (3 * mu - mu ^ 2) * ξ ^ 2 := by ring
      _ ≤ 2 * (E2H - ξ ^ 2) + 3 * mu * ξ ^ 2 := by
          have h1 : (1 + mu) * (E2H - ξ ^ 2) ≤ 2 * (E2H - ξ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) hvarH0
          have h2 : (3 * mu - mu ^ 2) * ξ ^ 2 ≤ 3 * mu * ξ ^ 2 := by
            have : 0 ≤ mu ^ 2 * ξ ^ 2 := by positivity
            nlinarith
          linarith
      _ ≤ 2 * C9 * O.trace.re ^ 2 * mx + 3 * mu * ξ ^ 2 := by nlinarith [hvarH']
  · have hG0 : ∀ (V : U (2 ^ n)) (b : Fin NM → Fin (2 ^ n)), Gammahat O k V b = 0 := by
      intro V b; unfold Gammahat; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have : var (cbneSetting ν ρ NM) (fun x => Gammahat O k x.1 x.2) = 0 := by
      unfold var expect; simp [hG0]
    rw [this]
    have : 0 ≤ 2 * C9 * O.trace.re ^ 2 * mx := by positivity
    have : 0 ≤ 3 * mu * xi ρ O k ^ 2 := by positivity
    linarith
