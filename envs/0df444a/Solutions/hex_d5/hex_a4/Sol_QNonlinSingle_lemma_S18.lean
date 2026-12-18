-- Prove2me | solution 1 for QNonlinSingle.lemma_S18
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:25:51.785646+00:00
-- url     : https://prove2.me/submissions/1c9441ed-8bd0-4ba9-8369-5d75b863dd9e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_06.hex_58.Def_QNonlinSingle_PTME
import Theorems.hex_71.hex_c0.Thm_QNonlinSingle_lemma_S17
import Theorems.hex_5d.hex_a0.Thm_QNonlinSingle_lemma_S19
open MeasureTheory Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

open QNonlinSingle
open RandomGateDesign.MasterBound

namespace S20Aux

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

lemma mem_cycleType_lt {k : ℕ} (π : Equiv.Perm (Fin k)) (hπ : π.cycleType ≠ {k}) (c : ℕ)
    (hc : c ∈ π.cycleType) : c < k := by
  have h1 := Equiv.Perm.le_card_support_of_mem_cycleType hc
  have h2 : π.support.card ≤ k := by
    have := Finset.card_le_univ π.support; simpa using this
  rcases Nat.lt_or_ge c k with h | h
  · exact h
  · exfalso
    have hck : c = k := by omega
    subst hck
    obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hc
    have hsum := Equiv.Perm.sum_cycleType π
    rw [hrest, Multiset.sum_cons] at hsum
    have hr0 : rest.sum = 0 := by omega
    have hrest0 : rest = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
      have hx2 : 2 ≤ x := Equiv.Perm.two_le_of_mem_cycleType (by rw [hrest]; exact Multiset.mem_cons_of_mem hx)
      have := Multiset.le_sum_of_mem hx
      omega
    apply hπ
    rw [hrest, hrest0]
    rfl

lemma inv_identity (ρ : Matrix ι ι ℂ) (hρ : IsDensity ρ) (k : ℕ) (hk : 2 ≤ k) :
    moment ρ k = (k : ℝ) * (zeta ρ k - ((k.factorial : ℝ))⁻¹ *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
        cycWeight (fun j => if j < k then moment ρ j else 0) π) := by
  have hm1 : moment ρ 1 = 1 := by unfold moment; rw [pow_one, hρ.2]; simp
  have hcongr : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
      cycWeight (fun j => if j < k then moment ρ j else 0) π = cycWeight (moment ρ) π := by
    intro π hπ
    have hπ' : π.cycleType ≠ {k} := (Finset.mem_filter.1 hπ).2
    unfold cycWeight
    have h1k : (1 : ℕ) < k := by omega
    simp only [h1k, if_true]
    congr 2
    apply Multiset.map_congr rfl
    intro c hc
    simp only [mem_cycleType_lt π hπ' c hc, if_true]
  rw [Finset.sum_congr rfl hcongr]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin k)))
    (fun π => π.cycleType = {k}) (cycWeight (moment ρ))
  have hkcyc : ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType = {k}),
      cycWeight (moment ρ) π = ((k - 1).factorial : ℝ) * moment ρ k := by
    have hc : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType = {k}),
        cycWeight (moment ρ) π = moment ρ k := by
      intro π hπ
      have := (Finset.mem_filter.1 hπ).2
      unfold cycWeight
      rw [this, hm1, one_pow, mul_one]
      simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard := Equiv.Perm.card_of_cycleType_singleton (α := Fin k) hk (by simp)
    simp only [Fintype.card_fin, Nat.choose_self, mul_one] at hcard
    exact_mod_cast hcard
  have hz := zeta_eq ρ hρ k
  rw [← hsplit, hkcyc] at hz
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      congr 1; omega
    exact_mod_cast this
  have hkf0 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [hz, hkf]
  field_simp
  ring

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

lemma multiset_prod_diff (s : Multiset ℕ) (a b : ℕ → ℝ) (δ M : ℝ) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (hab : ∀ c ∈ s, |a c - b c| ≤ δ) (ha : ∀ c ∈ s, |a c| ≤ M) (hb : ∀ c ∈ s, |b c| ≤ 1) :
    |(s.map a).prod| ≤ M ^ s.card ∧
      |(s.map a).prod - (s.map b).prod| ≤ s.card * M ^ s.card * δ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    have ih' := ih (fun x hx => hab x (Multiset.mem_cons_of_mem hx))
      (fun x hx => ha x (Multiset.mem_cons_of_mem hx)) (fun x hx => hb x (Multiset.mem_cons_of_mem hx))
    obtain ⟨hA, hAB⟩ := ih'
    have hac := ha c (Multiset.mem_cons_self c s)
    have hbc := hb c (Multiset.mem_cons_self c s)
    have habc := hab c (Multiset.mem_cons_self c s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    set A := (s.map a).prod
    set B := (s.map b).prod
    have hM0 : 0 ≤ M := by linarith
    have hMp : 1 ≤ M ^ s.card := one_le_pow₀ hM
    constructor
    · rw [abs_mul, pow_succ']
      exact mul_le_mul hac hA (abs_nonneg _) hM0
    · have hdecomp : a c * A - b c * B = (a c - b c) * A + b c * (A - B) := by ring
      rw [hdecomp]
      calc |(a c - b c) * A + b c * (A - B)| ≤ |(a c - b c) * A| + |b c * (A - B)| := abs_add_le _ _
        _ = |a c - b c| * |A| + |b c| * |A - B| := by rw [abs_mul, abs_mul]
        _ ≤ δ * M ^ s.card + 1 * (s.card * M ^ s.card * δ) := by
            apply add_le_add
            · exact mul_le_mul habc hA (abs_nonneg _) hδ
            · exact mul_le_mul hbc hAB (abs_nonneg _) zero_le_one
        _ = ((s.card : ℝ) + 1) * M ^ s.card * δ := by ring
        _ ≤ ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * δ := by
            push_cast
            apply mul_le_mul_of_nonneg_right _ hδ
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [pow_succ]
            nlinarith [pow_nonneg hM0 s.card]

lemma invZeta_one (ζh : ℕ → ℝ) : invZeta ζh 1 = 1 := by
  rw [invZeta, if_pos le_rfl]

lemma invZeta_ge2 (ζh : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    invZeta ζh k = (k : ℝ) * (ζh k - ((k.factorial : ℝ))⁻¹ *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
        cycWeight (fun j => if j < k then invZeta ζh j else 0) π) := by
  rw [invZeta, if_neg (by omega)]

lemma card_cycleType_le {k : ℕ} (π : Equiv.Perm (Fin k)) : π.cycleType.card ≤ k := by
  have h1 := Equiv.Perm.sum_cycleType_le π
  simp only [Fintype.card_fin] at h1
  have h2 : π.cycleType.card • 1 ≤ π.cycleType.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => by
      have := Equiv.Perm.two_le_of_mem_cycleType hx; omega)
  simp at h2
  omega


lemma zeta_eq' (σ : Matrix ι ι ℂ) (hH : σ.IsHermitian) (htr : σ.trace = 1) (k : ℕ) :
    zeta σ k = ((k.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin k), cycWeight (moment σ) π := by
  unfold zeta
  have hm1 : moment σ 1 = 1 := by unfold moment; rw [pow_one, htr]; simp
  have hterm : ∀ π : Equiv.Perm (Fin k), permTrace (fun _ => σ) π = ((cycWeight (moment σ) π : ℝ) : ℂ) := by
    intro π
    rw [permTrace_eq_pt, pt_eq_cycleType σ htr]
    unfold cycWeight
    rw [hm1, one_pow, mul_one]
    rw [show (((Multiset.map (moment σ) π.cycleType).prod : ℝ) : ℂ) =
        Complex.ofRealHom (Multiset.map (moment σ) π.cycleType).prod from rfl, map_multiset_prod,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro j _
    simp only [Function.comp_apply, Complex.ofRealHom_eq_coe]
    exact trace_pow_real σ hH j
  simp only [hterm]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma inv_identity' (σ : Matrix ι ι ℂ) (hH : σ.IsHermitian) (htr : σ.trace = 1) (k : ℕ) (hk : 2 ≤ k) :
    moment σ k = (k : ℝ) * (zeta σ k - ((k.factorial : ℝ))⁻¹ *
      ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
        cycWeight (fun j => if j < k then moment σ j else 0) π) := by
  have hm1 : moment σ 1 = 1 := by unfold moment; rw [pow_one, htr]; simp
  have hcongr : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType ≠ {k}),
      cycWeight (fun j => if j < k then moment σ j else 0) π = cycWeight (moment σ) π := by
    intro π hπ
    have hπ' : π.cycleType ≠ {k} := (Finset.mem_filter.1 hπ).2
    unfold cycWeight
    have h1k : (1 : ℕ) < k := by omega
    simp only [h1k, if_true]
    congr 2
    apply Multiset.map_congr rfl
    intro c hc
    simp only [mem_cycleType_lt π hπ' c hc, if_true]
  rw [Finset.sum_congr rfl hcongr]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin k)))
    (fun π => π.cycleType = {k}) (cycWeight (moment σ))
  have hkcyc : ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType = {k}),
      cycWeight (moment σ) π = ((k - 1).factorial : ℝ) * moment σ k := by
    have hc : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun π => π.cycleType = {k}),
        cycWeight (moment σ) π = moment σ k := by
      intro π hπ
      have := (Finset.mem_filter.1 hπ).2
      unfold cycWeight
      rw [this, hm1, one_pow, mul_one]
      simp
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard := Equiv.Perm.card_of_cycleType_singleton (α := Fin k) hk (by simp)
    simp only [Fintype.card_fin, Nat.choose_self, mul_one] at hcard
    exact_mod_cast hcard
  have hz := zeta_eq' σ hH htr k
  rw [← hsplit, hkcyc] at hz
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.factorial_succ]
      congr 1; omega
    exact_mod_cast this
  have hkf0 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [hz, hkf]
  field_simp
  ring

/-- Moments of a Hermitian matrix with `tr σ² ≤ 1`. -/
lemma moment_abs_le_herm (σ : Matrix ι ι ℂ) (hH : σ.IsHermitian) (h2 : (σ ^ 2).trace.re ≤ 1)
    (e : ℕ) (he : 2 ≤ e) : |moment σ e| ≤ 1 := by
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : σ = U * diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  clear_value U lam
  subst hspec
  have hsq : ∑ i, lam i ^ 2 ≤ 1 := by
    rw [tr_conj_pow U hU1 hU2] at h2
    have : ∑ i, ((lam i : ℂ)) ^ 2 = ((∑ i, lam i ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re] at h2
    exact h2
  have hl1 : ∀ i, |lam i| ≤ 1 := by
    intro i
    have : lam i ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (fun j _ => sq_nonneg (lam j))
      (Finset.mem_univ i)) hsq
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (lam i ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
      _ = 1 := Real.sqrt_one
  unfold moment
  rw [tr_conj_pow U hU1 hU2]
  have : ∑ i, ((lam i : ℂ)) ^ e = ((∑ i, lam i ^ e : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hsq)
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [abs_pow]
  have h0 := abs_nonneg (lam i)
  calc |lam i| ^ e = |lam i| ^ 2 * |lam i| ^ (e - 2) := by rw [← pow_add]; congr 1; omega
    _ ≤ |lam i| ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 (hl1 i)) (by positivity)
    _ = lam i ^ 2 := by rw [mul_one, sq_abs]

section PT

variable {nA1 nB : ℕ}

lemma pt_herm (ρ : OpAB nA1 nB) (hH : ρ.IsHermitian) : (partialTransposeB ρ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, partialTransposeB]
  exact hH.apply (x.1, y.2) (y.1, x.2)

lemma pt_trace (ρ : OpAB nA1 nB) : (partialTransposeB ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTransposeB]

lemma pt_sq (ρ : OpAB nA1 nB) : ((partialTransposeB ρ) ^ 2).trace = (ρ ^ 2).trace := by
  simp only [sq, Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeB,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  calc _ = ∑ b', ∑ b, ∑ a', ρ (a, b) (a', b') * ρ (a', b') (a, b) :=
        Finset.sum_congr rfl (fun b' _ => Finset.sum_comm)
    _ = ∑ b, ∑ b', ∑ a', ρ (a, b) (a', b') * ρ (a', b') (a, b) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

lemma zetaPT_eq (ρ : OpAB nA1 nB) (k : ℕ) : zetaPT ρ k = zeta (partialTransposeB ρ) k := by
  unfold zetaPT zeta
  congr 2
  refine Finset.sum_congr rfl (fun π _ => ?_)
  -- left side
  have hL : (tensorProd (fun _ => ρ) * ptPermOp (nA1 := nA1) (nB := nB) π).trace =
      ∑ x : Fin k → Fin (dimA nA1 nB) × Fin (2 ^ nB),
        ∏ l, ρ (x l) ((x (π.symm l)).1, (x (π l)).2) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (fun l => ((x (π.symm l)).1, (x (π l)).2))]
    · simp only [tensorProd, ptPermOp, permOp]
      rw [if_pos, if_pos, mul_one, mul_one]
      · funext l; simp
      · funext l; simp
    · intro y _ hy
      simp only [ptPermOp, permOp]
      by_cases h1 : (fun l => (y l).1) = (fun l => (x l).1) ∘ ⇑π.symm
      · by_cases h2 : (fun l => (x l).2) = (fun l => (y l).2) ∘ ⇑π.symm
        · exfalso; apply hy
          funext l
          apply Prod.ext
          · have := congrFun h1 l; simpa using this
          · have := congrFun h2 (π l); simp at this; exact this.symm
        · rw [if_neg h2]; simp
      · rw [if_neg h1]; simp
    · simp
  have hR : permTrace (fun _ => partialTransposeB ρ) π =
      ∑ x : Fin k → Fin (dimA nA1 nB) × Fin (2 ^ nB),
        ∏ l, partialTransposeB ρ (x l) (x (π.symm l)) := by
    unfold permTrace
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorProd, permOp]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (x ∘ π.symm)]
    · rw [if_pos rfl, mul_one]; rfl
    · intro j _ hj; rw [if_neg hj, mul_zero]
    · simp
  rw [hL, hR]
  let φ : (Fin k → Fin (dimA nA1 nB) × Fin (2 ^ nB)) ≃ (Fin k → Fin (dimA nA1 nB) × Fin (2 ^ nB)) :=
    { toFun := fun x l => ((x l).1, (x (π.symm l)).2)
      invFun := fun x l => ((x l).1, (x (π l)).2)
      left_inv := fun x => by funext l; simp
      right_inv := fun x => by funext l; simp }
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun l _ => ?_))
  simp [φ, partialTransposeB]

end PT

end S20Aux

namespace PTAux

variable {nA1 nB : ℕ}

/-- Indicator of the `A₁`-outcome `b`. -/
def chi (b : Fin (2 ^ nA1)) (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) : ℂ :=
  if (splitA nA1 nB p.1).1 = b then 1 else 0

/-- Swap of the `A₂` and `B` registers. -/
def tauF (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) : Fin (dimA nA1 nB) × Fin (2 ^ nB) :=
  ((splitA nA1 nB).symm ((splitA nA1 nB p.1).1, p.2), (splitA nA1 nB p.1).2)

lemma tauF_tauF (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) : tauF (tauF p) = p := by
  unfold tauF
  simp only [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp only
    rw [Equiv.symm_apply_eq]
  · rfl

def tau : Equiv.Perm (Fin (dimA nA1 nB) × Fin (2 ^ nB)) :=
  { toFun := tauF, invFun := tauF, left_inv := tauF_tauF, right_inv := tauF_tauF }

lemma chi_tau (b : Fin (2 ^ nA1)) (p : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    chi b (tauF p) = chi b p := by
  unfold chi tauF
  simp only [Equiv.apply_symm_apply]

lemma eq_iff_split (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    p = q ↔ ((splitA nA1 nB p.1).1 = (splitA nA1 nB q.1).1 ∧
      (splitA nA1 nB p.1).2 = (splitA nA1 nB q.1).2 ∧ p.2 = q.2) := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h1, h2, h3⟩
    apply Prod.ext _ h3
    exact (splitA nA1 nB).injective (Prod.ext h1 h2)

lemma eq_tau_iff (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    p = tauF q ↔ ((splitA nA1 nB p.1).1 = (splitA nA1 nB q.1).1 ∧
      (splitA nA1 nB p.1).2 = q.2 ∧ p.2 = (splitA nA1 nB q.1).2) := by
  rw [eq_iff_split]
  unfold tauF
  simp only [Equiv.apply_symm_apply]

lemma povm_eq (x : Fin (2 ^ nA1) × Bool) (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    ptmePovm (nA1 := nA1) (nB := nB) x p q =
      chi x.1 p * chi x.1 q * ((if p = q then 1 else 0) +
        (sgn x.2 : ℂ) * (if p = tauF q then 1 else 0)) / 2 := by
  unfold ptmePovm chi
  by_cases h1 : (splitA nA1 nB p.1).1 = x.1
  · by_cases h2 : (splitA nA1 nB q.1).1 = x.1
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, one_mul, one_mul]
      have e1 : ((splitA nA1 nB p.1).2 = (splitA nA1 nB q.1).2 ∧ p.2 = q.2) ↔ p = q := by
        rw [eq_iff_split]; exact ⟨fun h => ⟨h1.trans h2.symm, h⟩, fun h => h.2⟩
      have e2 : ((splitA nA1 nB p.1).2 = q.2 ∧ p.2 = (splitA nA1 nB q.1).2) ↔ p = tauF q := by
        rw [eq_tau_iff]; exact ⟨fun h => ⟨h1.trans h2.symm, h⟩, fun h => h.2⟩
      by_cases h3 : p = q
      · rw [if_pos (e1.mpr h3), if_pos h3]
        by_cases h4 : p = tauF q
        · rw [if_pos (e2.mpr h4), if_pos h4]
        · rw [if_neg (fun h => h4 (e2.mp h)), if_neg h4]
      · rw [if_neg (fun h => h3 (e1.mp h)), if_neg h3]
        by_cases h4 : p = tauF q
        · rw [if_pos (e2.mpr h4), if_pos h4]
        · rw [if_neg (fun h => h4 (e2.mp h)), if_neg h4]
    · rw [if_neg (fun h => h2 h.2), if_neg h2]; simp
  · rw [if_neg (fun h => h1 h.1), if_neg h1]; simp

lemma sgn_sq (r : Bool) : (sgn r : ℂ) * (sgn r : ℂ) = 1 := by
  cases r <;> simp [sgn]

lemma sgn_conj (r : Bool) : star (sgn r : ℂ) = (sgn r : ℂ) := by
  simp [Complex.star_def]

lemma povm_quad_nonneg (x : Fin (2 ^ nA1) × Bool) (z : Fin (dimA nA1 nB) × Fin (2 ^ nB) → ℂ) :
    0 ≤ (∑ p, ∑ q, star (z p) * ptmePovm (nA1 := nA1) (nB := nB) x p q * z q).re := by
  set σ : ℂ := (sgn x.2 : ℂ) with hσ
  set u : Fin (dimA nA1 nB) × Fin (2 ^ nB) → ℂ := fun p => chi x.1 p * z p with hu
  have hchi2 : ∀ p : Fin (dimA nA1 nB) × Fin (2 ^ nB), chi x.1 p * chi x.1 p = chi x.1 p := by
    intro p; unfold chi; split_ifs <;> simp
  have hchir : ∀ p : Fin (dimA nA1 nB) × Fin (2 ^ nB), star (chi x.1 p) = chi x.1 p := by
    intro p; unfold chi; split_ifs <;> simp
  have hinner : ∀ p, ∑ q, star (z p) * ptmePovm (nA1 := nA1) (nB := nB) x p q * z q =
      star (u p) * (u p + σ * u (tauF p)) / 2 := by
    intro p
    simp_rw [povm_eq, ← hσ]
    have : ∀ q, star (z p) * (chi x.1 p * chi x.1 q * ((if p = q then 1 else 0) +
        σ * (if p = tauF q then 1 else 0)) / 2) * z q =
        (star (z p) * chi x.1 p / 2) * ((if p = q then chi x.1 q * z q else 0) +
          σ * (if q = tauF p then chi x.1 q * z q else 0)) := by
      intro q
      have hpq : (p = tauF q) ↔ (q = tauF p) := by
        constructor
        · intro h; rw [h, tauF_tauF]
        · intro h; rw [h, tauF_tauF]
      by_cases h1 : p = q
      · by_cases h2 : q = tauF p
        · rw [if_pos h1, if_pos h1, if_pos (hpq.mpr h2), if_pos h2]; ring
        · rw [if_pos h1, if_pos h1, if_neg (fun h => h2 (hpq.mp h)), if_neg h2]; ring
      · by_cases h2 : q = tauF p
        · rw [if_neg h1, if_neg h1, if_pos (hpq.mpr h2), if_pos h2]; ring
        · rw [if_neg h1, if_neg h1, if_neg (fun h => h2 (hpq.mp h)), if_neg h2]; ring
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, hu, star_mul', hchir, chi_tau]
    have h3 : chi x.1 p * z p = chi x.1 p * (chi x.1 p * z p) := by
      rw [← mul_assoc, hchi2]
    rw [h3]
    ring_nf
  simp_rw [hinner]
  -- symmetrize
  set S : ℂ := ∑ p, star (u p) * (u p + σ * u (tauF p)) with hS
  have hS' : S = ∑ p, star (u (tauF p)) * (u (tauF p) + σ * u p) := by
    rw [hS]
    have := Equiv.sum_comp (tau (nA1 := nA1) (nB := nB))
      (fun p => star (u p) * (u p + σ * u (tauF p)))
    rw [← this]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    show star (u (tauF p)) * (u (tauF p) + σ * u (tauF (tauF p))) = _
    rw [tauF_tauF]
  have h2S : 2 * S = ∑ p, star (u p + σ * u (tauF p)) * (u p + σ * u (tauF p)) := by
    have : 2 * S = S + S := by ring
    rw [this]
    nth_rewrite 2 [hS']
    rw [hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hsq := sgn_sq x.2
    simp only [hu, hσ, star_add, star_mul', sgn_conj]
    linear_combination (-(star (chi x.1 (tauF p)) * star (z (tauF p)) *
      (chi x.1 (tauF p) * z (tauF p)))) * hsq
  have hnn : 0 ≤ ∑ p, star (u p + σ * u (tauF p)) * (u p + σ * u (tauF p)) :=
    Finset.sum_nonneg (fun p _ => star_mul_self_nonneg _)
  have hS0 : 0 ≤ S := by
    have : S = (2 * S) / 2 := by ring
    rw [this, h2S]
    exact div_nonneg hnn (by norm_num)
  have hsum : ∑ p, star (u p) * (u p + σ * u (tauF p)) / 2 = S / 2 := by
    rw [hS, Finset.sum_div]
  rw [hsum]
  have := div_nonneg hS0 (show (0:ℂ) ≤ 2 by norm_num)
  exact (Complex.le_def.mp this).1

end PTAux

namespace PTAux

variable {nA1 nB : ℕ}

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


/-- The dilated unitary `U ⊗ I_B`. -/
def Wd (V : U (dimA nA1 nB)) : OpAB nA1 nB :=
  Matrix.kroneckerMap (· * ·) (V : Matrix (Fin (dimA nA1 nB)) (Fin (dimA nA1 nB)) ℂ)
    (1 : Matrix (Fin (2 ^ nB)) (Fin (2 ^ nB)) ℂ)

lemma ptmeProb_eq (ρ : OpAB nA1 nB) (V : U (dimA nA1 nB)) (x : Fin (2 ^ nA1) × Bool) :
    ptmeProb ρ V x = (Wd V * ρ * star (Wd V) * ptmePovm x).trace.re := rfl

lemma Wd_star_mul (V : U (dimA nA1 nB)) : star (Wd V) * Wd V = 1 := by
  unfold Wd
  have hV : star (V : Matrix (Fin (dimA nA1 nB)) (Fin (dimA nA1 nB)) ℂ) *
      (V : Matrix (Fin (dimA nA1 nB)) (Fin (dimA nA1 nB)) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp V.2
  rw [Matrix.star_eq_conjTranspose]
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
    hV, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

lemma ptmeProb_nonneg (ρ : OpAB nA1 nB) (hρ : IsDensity ρ) (V : U (dimA nA1 nB))
    (x : Fin (2 ^ nA1) × Bool) : 0 ≤ ptmeProb ρ V x := by
  obtain ⟨B, hB⟩ := psd_factor ρ hρ.1
  rw [ptmeProb_eq]
  set C : OpAB nA1 nB := B * star (Wd V) with hC
  have hY : Wd V * ρ * star (Wd V) = Cᴴ * C := by
    rw [hB, hC, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hY, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have h := povm_quad_nonneg (nA1 := nA1) (nB := nB) x (fun q => star (C i q))
  have heq : ∑ q, (∑ p, C i p * ptmePovm x p q) * star (C i q) =
      ∑ p, ∑ q, star (star (C i p)) * ptmePovm x p q * star (C i q) := by
    simp only [star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  exact h

lemma povm_sum (p q : Fin (dimA nA1 nB) × Fin (2 ^ nB)) :
    ∑ x : Fin (2 ^ nA1) × Bool, ptmePovm (nA1 := nA1) (nB := nB) x p q =
      if p = q then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [povm_eq, Fintype.sum_bool]
  have hs : ∀ b : Fin (2 ^ nA1), chi b p * chi b q * ((if p = q then 1 else 0) +
        (sgn true : ℂ) * (if p = tauF q then 1 else 0)) / 2 +
      chi b p * chi b q * ((if p = q then 1 else 0) +
        (sgn false : ℂ) * (if p = tauF q then 1 else 0)) / 2 =
      chi b p * chi b q * (if p = q then 1 else 0) := by
    intro b; simp only [sgn, if_true, Bool.false_eq_true, if_false]; push_cast
    split_ifs <;> ring
  simp_rw [hs]
  by_cases h : p = q
  · subst h
    simp only [if_true, mul_one]
    unfold chi
    simp
  · simp [h]

lemma sum_ptmeProb (ρ : OpAB nA1 nB) (hρ : IsDensity ρ) (V : U (dimA nA1 nB)) :
    ∑ x : Fin (2 ^ nA1) × Bool, ptmeProb ρ V x = 1 := by
  simp_rw [ptmeProb_eq]
  rw [← Complex.re_sum]
  have h1 : ∑ x : Fin (2 ^ nA1) × Bool, (Wd V * ρ * star (Wd V) * ptmePovm x).trace =
      (Wd V * ρ * star (Wd V) * ∑ x : Fin (2 ^ nA1) × Bool, ptmePovm (nA1 := nA1) (nB := nB) x).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum]
  have h2 : ∑ x : Fin (2 ^ nA1) × Bool, ptmePovm (nA1 := nA1) (nB := nB) x = 1 := by
    ext p q
    rw [Matrix.sum_apply, povm_sum, Matrix.one_apply]
  rw [h1, h2, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Wd_star_mul,
    Matrix.one_mul, hρ.2]
  simp

lemma continuous_ptmeProb (ρ : OpAB nA1 nB) (x : Fin (2 ^ nA1) × Bool) :
    Continuous (fun V : U (dimA nA1 nB) => ptmeProb ρ V x) := by
  have hW : Continuous (fun V : U (dimA nA1 nB) => Wd V) := by
    unfold Wd
    refine continuous_matrix fun p q => ?_
    simp only [Matrix.kroneckerMap_apply]
    exact (continuous_subtype_val.matrix_elem _ _).mul continuous_const
  simp_rw [ptmeProb_eq]
  exact Complex.continuous_re.comp
    ((((hW.matrix_mul continuous_const).matrix_mul hW.star).matrix_mul
      continuous_const).matrix_trace)

end PTAux

namespace GenAux

instance compact_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    CompactSpace (Matrix.unitaryGroup ι ℂ) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hK : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hC : IsClosed ((Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) := by
    have : ((Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) = {A | star A * A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_eq (continuous_star.matrix_mul continuous_id) continuous_const
  refine hK.of_isClosed_subset hC ?_
  intro U hU i _ j _
  simpa using entry_norm_bound_of_unitary hU i j

instance secondCountable_unitary (ι : Type) [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) := by
  haveI : SecondCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _


variable {m : ℕ} {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

lemma expect_setting_gen (ν : Measure (U m)) [IsFiniteMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NM : ℕ}
    (f : (Fin NM → X) → ℝ) :
    expect (settingLaw ν P NM) (fun x => f x.2) =
      ∫ V, ∑ b : Fin NM → X, (∏ i, P V (b i)) * f b ∂ν := by
  have hcontP : ∀ b : Fin NM → X, Continuous (fun V : U m => ∏ i, P V (b i)) :=
    fun b => continuous_finset_prod _ fun i _ => hPc (b i)
  have hintP : ∀ b : Fin NM → X, Integrable (fun V : U m => ∏ i, P V (b i)) ν :=
    fun b => (hcontP b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ (b : Fin NM → X) (V : U m), 0 ≤ ∏ i, P V (b i) :=
    fun b V => Finset.prod_nonneg fun i _ => hP0 V (b i)
  haveI : ∀ b : Fin NM → X,
      IsFiniteMeasure (ν.withDensity fun V => ENNReal.ofReal (∏ i, P V (b i))) :=
    fun b => isFiniteMeasure_withDensity_ofReal (hintP b).2
  have hmeas : Measurable (fun x : U m × (Fin NM → X) => f x.2) :=
    (measurable_of_finite f).comp measurable_snd
  unfold expect settingLaw
  rw [integral_finsetSum_measure]
  · rw [integral_finset_sum _ (fun b _ => (hintP b).mul_const _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_map (show Measurable (fun V : U m => (V, b)) from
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

/-- Marginal law of the outcomes of one setting. -/
noncomputable def qw (ν : Measure (U m)) (P : U m → X → ℝ) {NM : ℕ} (b : Fin NM → X) : ℝ :=
  ∫ V, ∏ i, P V (b i) ∂ν

lemma qw_nonneg (ν : Measure (U m)) (P : U m → X → ℝ) (hP0 : ∀ V x, 0 ≤ P V x) {NM : ℕ}
    (b : Fin NM → X) : 0 ≤ qw ν P b :=
  integral_nonneg fun V => Finset.prod_nonneg fun i _ => hP0 V (b i)

lemma sum_qw (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hPc : ∀ x, Continuous (fun V => P V x)) (hP1 : ∀ V, ∑ x, P V x = 1) {NM : ℕ} :
    ∑ b : Fin NM → X, qw ν P b = 1 := by
  unfold qw
  rw [← integral_finset_sum _ (fun b _ => (continuous_finset_prod _ fun i _ =>
    hPc (b i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have : ∀ V : U m, ∑ b : Fin NM → X, ∏ i, P V (b i) = 1 := by
    intro V
    rw [← Fintype.prod_sum (fun (_ : Fin NM) (y : X) => P V y), hP1 V]
    simp
  simp_rw [this]
  simp

lemma expect_snd_eq (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NM : ℕ}
    (f : (Fin NM → X) → ℝ) :
    expect (settingLaw ν P NM) (fun x => f x.2) = ∑ b, qw ν P b * f b := by
  rw [expect_setting_gen ν P hP0 hPc f]
  rw [integral_finset_sum _ (fun b _ => ((continuous_finset_prod _ fun i _ =>
    hPc (b i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [integral_mul_const]
  rfl

lemma var_snd_eq (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NM : ℕ}
    (f : (Fin NM → X) → ℝ) :
    var (settingLaw ν P NM) (fun x => f x.2) =
      ∑ b, qw ν P b * (f b - expect (settingLaw ν P NM) (fun x => f x.2)) ^ 2 := by
  unfold var
  exact expect_snd_eq ν P hP0 hPc (fun b => (f b - expect (settingLaw ν P NM) (fun x => f x.2)) ^ 2)

open Classical in
lemma experimentLaw_snd (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x)) {NU NM : ℕ}
    (B : Set (Fin NU → Fin NM → X)) :
    experimentLaw ν P NU NM {ω | ω.2 ∈ B} =
      ∑ bs : Fin NU → Fin NM → X,
        (if bs ∈ B then ENNReal.ofReal (∏ s, qw ν P (bs s)) else 0) := by
  classical
  unfold experimentLaw
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun bs _ => ?_)
  have hB : MeasurableSet {ω : (Fin NU → U m) × (Fin NU → Fin NM → X) | ω.2 ∈ B} :=
    measurable_snd (Set.toFinite B).measurableSet
  rw [Measure.map_apply (show Measurable (fun Vs : Fin NU → U m => (Vs, bs)) from
    measurable_id.prodMk measurable_const) hB]
  by_cases h : bs ∈ B
  · have hpre : (fun Vs : Fin NU → U m => (Vs, bs)) ⁻¹'
        {ω : (Fin NU → U m) × (Fin NU → Fin NM → X) | ω.2 ∈ B} = Set.univ := by
      ext Vs; simp [h]
    rw [hpre, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, if_pos h]
    have hcont : Continuous (fun Vs : Fin NU → U m => ∏ s, ∏ i, P (Vs s) (bs s i)) :=
      continuous_finset_prod _ fun s _ => continuous_finset_prod _ fun i _ =>
        (hPc (bs s i)).comp (continuous_apply s)
    have hint : Integrable (fun Vs : Fin NU → U m => ∏ s, ∏ i, P (Vs s) (bs s i))
        (Measure.pi fun _ : Fin NU => ν) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin NU => ν]
        (fun Vs : Fin NU → U m => ∏ s, ∏ i, P (Vs s) (bs s i)) :=
      Filter.Eventually.of_forall fun Vs => Finset.prod_nonneg fun s _ =>
        Finset.prod_nonneg fun i _ => hP0 (Vs s) (bs s i)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    exact integral_fintype_prod_eq_prod (fun s (V : U m) => ∏ i, P V (bs s i))
  · have hpre : (fun Vs : Fin NU → U m => (Vs, bs)) ⁻¹'
        {ω : (Fin NU → U m) × (Fin NU → Fin NM → X) | ω.2 ∈ B} = ∅ := by
      ext Vs; simp [h]
    rw [hpre, measure_empty, if_neg h]

end GenAux

namespace GenAux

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

lemma design_succ {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ] (m : ℕ)
    (h : IsExactDesign μ ν (m + 1)) : IsExactDesign μ ν m := by
  refine ⟨h.1, ?_⟩
  haveI := h.1
  set x0 : Fin d := ⟨0, hd⟩
  funext p q
  rw [← integral_tensorMoment_entry ν m p q, ← integral_tensorMoment_entry μ m p q]
  simp_rw [tensorMoment_snoc_sum _ x0 p q]
  rw [integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    integral_finset_sum _ (fun j _ => (continuous_tensorMoment_entry _ _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [integral_tensorMoment_entry, integral_tensorMoment_entry, h.2]

lemma design_le {d : ℕ} (hd : 0 < d) (μ ν : Measure (U d)) [IsProbabilityMeasure μ] (k m : ℕ)
    (hkm : k ≤ m) (h : IsExactDesign μ ν m) : IsExactDesign μ ν k := by
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih (by omega) (design_succ hd μ ν m h)
    · have : k = m + 1 := by omega
      subst this; exact h

lemma second_moment {X : Type} [Fintype X] {NU : ℕ} (q g : X → ℝ) (hq1 : ∑ b, q b = 1)
    (hg0 : ∑ b, q b * g b = 0) :
    ∑ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2 = NU * ∑ b, q b * g b ^ 2 := by
  classical
  have key : ∀ s s' : Fin NU, ∑ bs : Fin NU → X, (∏ r, q (bs r)) * (g (bs s) * g (bs s')) =
      if s = s' then ∑ b, q b * g b ^ 2 else 0 := by
    intro s s'
    have h1 : ∀ bs : Fin NU → X, (∏ r, q (bs r)) * (g (bs s) * g (bs s')) =
        ∏ r, (q (bs r) * ((if r = s then g (bs r) else 1) * (if r = s' then g (bs r) else 1))) := by
      intro bs
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' Finset.univ s (fun r => g (bs r)),
        Finset.prod_ite_eq' Finset.univ s' (fun r => g (bs r))]
      simp
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun r b => q b * ((if r = s then g b else 1) * (if r = s' then g b else 1)))]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    have hrest : ∀ r ∈ Finset.univ.erase s,
        ∑ b, q b * ((if r = s then g b else 1) * (if r = s' then g b else 1)) =
          if r = s' then 0 else 1 := by
      intro r hr
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      by_cases hrs' : r = s'
      · subst hrs'
        simp [hrs, hg0]
      · simp [hrs, hrs', hq1]
    rw [Finset.prod_congr rfl hrest]
    by_cases hss : s = s'
    · subst hss
      have hrest' : ∏ r ∈ Finset.univ.erase s, (if r = s then (0:ℝ) else 1) = 1 :=
        Finset.prod_eq_one (fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr)])
      rw [hrest', mul_one, if_pos rfl]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp [sq]
    · rw [if_neg hss]
      have h0 : ∑ b, q b * ((if s = s then g b else 1) * (if s = s' then g b else 1)) = 0 := by
        simp [hss, hg0]
      rw [h0, zero_mul]
  have hexp : ∀ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2 =
      ∑ s, ∑ s', (∏ r, q (bs r)) * (g (bs s) * g (bs s')) := by
    intro bs
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
  calc ∑ bs : Fin NU → X, (∏ s, q (bs s)) * (∑ s, g (bs s)) ^ 2
      = ∑ bs : Fin NU → X, ∑ s, ∑ s', (∏ r, q (bs r)) * (g (bs s) * g (bs s')) :=
        Finset.sum_congr rfl (fun bs _ => hexp bs)
    _ = ∑ s : Fin NU, ∑ s' : Fin NU, ∑ bs : Fin NU → X,
          (∏ r, q (bs r)) * (g (bs s) * g (bs s')) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ s : Fin NU, ∑ s' : Fin NU, (if s = s' then ∑ b, q b * g b ^ 2 else 0) := by
        simp_rw [key]
    _ = NU * ∑ b, q b * g b ^ 2 := by
        simp [Finset.sum_ite_eq]

lemma chebyshev_discrete {X : Type} [Fintype X] {NU : ℕ} (hNU : 0 < NU) (q f : X → ℝ)
    (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b, q b = 1) (m : ℝ) (hm : ∑ b, q b * f b = m) (η : ℝ)
    (hη : 0 < η) :
    ∑ bs : Fin NU → X, (if η < |(NU : ℝ)⁻¹ * ∑ s, f (bs s) - m| then ∏ s, q (bs s) else 0) ≤
      (∑ b, q b * (f b - m) ^ 2) / (NU * η ^ 2) := by
  classical
  have hg0 : ∑ b, q b * (f b - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hm, ← Finset.sum_mul, hq1, one_mul, sub_self]
  have h2 := second_moment (NU := NU) q (fun b => f b - m) hq1 hg0
  have hNUr : (0:ℝ) < NU := by exact_mod_cast hNU
  have hpt : ∀ bs : Fin NU → X,
      (if η < |(NU : ℝ)⁻¹ * ∑ s, f (bs s) - m| then ∏ s, q (bs s) else 0) ≤
        (∏ s, q (bs s)) * (∑ s, (f (bs s) - m)) ^ 2 / ((NU : ℝ) ^ 2 * η ^ 2) := by
    intro bs
    have hw : 0 ≤ ∏ s, q (bs s) := Finset.prod_nonneg fun s _ => hq0 _
    split_ifs with h
    · have heq : (NU : ℝ)⁻¹ * ∑ s, f (bs s) - m = (NU : ℝ)⁻¹ * ∑ s, (f (bs s) - m) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [heq, abs_mul, abs_inv, abs_of_pos hNUr] at h
      have h3 : η * NU < |∑ s, (f (bs s) - m)| := by
        have := mul_lt_mul_of_pos_left h hNUr
        rw [← mul_assoc, mul_inv_cancel₀ hNUr.ne', one_mul] at this
        linarith
      have h4 : (η * NU) ^ 2 ≤ (∑ s, (f (bs s) - m)) ^ 2 := by
        rw [← sq_abs (∑ s, (f (bs s) - m))]
        exact pow_le_pow_left₀ (by positivity) h3.le 2
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hw, h4]
    · exact div_nonneg (mul_nonneg hw (sq_nonneg _)) (by positivity)
  calc _ ≤ ∑ bs : Fin NU → X,
        (∏ s, q (bs s)) * (∑ s, (f (bs s) - m)) ^ 2 / ((NU : ℝ) ^ 2 * η ^ 2) :=
        Finset.sum_le_sum (fun bs _ => hpt bs)
    _ = (NU * ∑ b, q b * (f b - m) ^ 2) / ((NU : ℝ) ^ 2 * η ^ 2) := by
        rw [← Finset.sum_div, h2]
    _ = _ := by field_simp


end GenAux
namespace S18Aux

lemma abs_prod_moment_le_herm {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hH : σ.IsHermitian) (h2 : (σ ^ 2).trace.re ≤ 1)
    (s : Multiset ℕ) (hs : ∀ c ∈ s, 2 ≤ c) : |(s.map (moment σ)).prod| ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, abs_mul]
    have h1 : |moment σ a| ≤ 1 :=
      S20Aux.moment_abs_le_herm σ hH h2 a (hs a (Multiset.mem_cons_self a s))
    have h2' : |(s.map (moment σ)).prod| ≤ 1 :=
      ih (fun c hc => hs c (Multiset.mem_cons_of_mem hc))
    calc |moment σ a| * |(s.map (moment σ)).prod| ≤ 1 * 1 :=
          mul_le_mul h1 h2' (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma zetaPT_abs_le_one {nA1 nB : ℕ} (ρ : OpAB nA1 nB) (hρ : IsDensity ρ) (k : ℕ) :
    |zetaPT ρ k| ≤ 1 := by
  set σ := partialTransposeB ρ with hσ
  have hH : σ.IsHermitian := S20Aux.pt_herm ρ hρ.1.1
  have htr : σ.trace = 1 := by rw [hσ, S20Aux.pt_trace, hρ.2]
  have h2 : (σ ^ 2).trace.re ≤ 1 := by
    rw [hσ, S20Aux.pt_sq]
    have := S20Aux.moment_abs_le ρ hρ 2 (by norm_num)
    unfold moment at this
    exact le_trans (le_abs_self _) this
  rw [S20Aux.zetaPT_eq, S20Aux.zeta_eq' σ hH htr k]
  have hm1 : moment σ 1 = 1 := by unfold moment; rw [pow_one, htr]; simp
  have hcw : ∀ π : Equiv.Perm (Fin k), |cycWeight (moment σ) π| ≤ 1 := by
    intro π
    unfold cycWeight
    rw [hm1, one_pow, mul_one]
    exact abs_prod_moment_le_herm σ hH h2 _ (fun c hc => Equiv.Perm.two_le_of_mem_cycleType hc)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  rw [abs_mul, abs_inv, abs_of_pos hfac]
  rw [inv_mul_le_iff₀ hfac, mul_one]
  calc |∑ π : Equiv.Perm (Fin k), cycWeight (moment σ) π|
      ≤ ∑ π : Equiv.Perm (Fin k), |cycWeight (moment σ) π| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ π : Equiv.Perm (Fin k), (1 : ℝ) := Finset.sum_le_sum (fun π _ => hcw π)
    _ = k.factorial := by simp [Fintype.card_perm]

lemma choose_step (N k i : ℕ) (hi : i < k) (hkN : k ≤ N) :
    N.choose i * (N - k + 1) ≤ N.choose (i + 1) * k := by
  have h := Nat.choose_succ_right_eq N i
  have h1 : N - k + 1 ≤ N - i := by omega
  calc N.choose i * (N - k + 1) ≤ N.choose i * (N - i) := Nat.mul_le_mul_left _ h1
    _ = N.choose (i + 1) * (i + 1) := h.symm
    _ ≤ N.choose (i + 1) * k := Nat.mul_le_mul_left _ (by omega)

lemma choose_ratio (N k : ℕ) (hkN : k ≤ N) :
    ∀ j, j ≤ k → N.choose (k - j) * (N - k + 1) ^ j ≤ N.choose k * k ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := choose_step N k (k - (j + 1)) (by omega) hkN
    have e : k - (j + 1) + 1 = k - j := by omega
    rw [e] at h2
    calc N.choose (k - (j + 1)) * (N - k + 1) ^ (j + 1)
        = (N.choose (k - (j + 1)) * (N - k + 1)) * (N - k + 1) ^ j := by ring
      _ ≤ (N.choose (k - j) * k) * (N - k + 1) ^ j := Nat.mul_le_mul_right _ h2
      _ = (N.choose (k - j) * (N - k + 1) ^ j) * k := by ring
      _ ≤ (N.choose k * k ^ j) * k := Nat.mul_le_mul_right _ h1
      _ = N.choose k * k ^ (j + 1) := by ring

lemma choose_ratio_real (N k j : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) (hj : j ≤ k) :
    (N.choose (k - j) : ℝ) * (N : ℝ) ^ j ≤ (N.choose k : ℝ) * (k : ℝ) ^ (2 * j) := by
  have h1 := choose_ratio N k hkN j hj
  have h2 : N ≤ k * (N - k + 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, N = k + r := ⟨N - k, by omega⟩
    have : k + r - k + 1 = r + 1 := by omega
    rw [this]; nlinarith
  have h3 : N ^ j ≤ k ^ j * (N - k + 1) ^ j := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h2 j
  have h4 : N.choose (k - j) * N ^ j ≤ N.choose k * k ^ (2 * j) := by
    calc N.choose (k - j) * N ^ j ≤ N.choose (k - j) * (k ^ j * (N - k + 1) ^ j) :=
          Nat.mul_le_mul_left _ h3
      _ = (N.choose (k - j) * (N - k + 1) ^ j) * k ^ j := by ring
      _ ≤ (N.choose k * k ^ j) * k ^ j := Nat.mul_le_mul_right _ h1
      _ = N.choose k * k ^ (2 * j) := by ring
  exact_mod_cast h4

lemma card_overlap {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) (j : ℕ) :
    ((kSubsets N k).filter (fun T => (S ∩ T).card = j)).card ≤ k.choose j * N.choose (k - j) := by
  classical
  have hmaps : ∀ T ∈ (kSubsets N k).filter (fun T => (S ∩ T).card = j),
      (S ∩ T, T \ S) ∈ (S.powersetCard j) ×ˢ ((Finset.univ : Finset (Fin N)).powersetCard (k - j)) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    have hTc : T.card = k := (Finset.mem_powersetCard.mp hT.1).2
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_left, hT.2⟩, ⟨Finset.subset_univ _, ?_⟩⟩
    have := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at this
    have hj := hT.2
    show (T \ S).card = k - j
    omega
  have hinj : Set.InjOn (fun T : Finset (Fin N) => (S ∩ T, T \ S))
      ((kSubsets N k).filter (fun T => (S ∩ T).card = j) : Set (Finset (Fin N))) := by
    intro T1 _ T2 _ h
    simp only [Prod.mk.injEq] at h
    have e1 : T1 = (S ∩ T1) ∪ (T1 \ S) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    have e2 : T2 = (S ∩ T2) ∪ (T2 \ S) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [e1, e2, h.1, h.2]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, hS] at this
  exact this

end S18Aux
namespace GenAux

variable {m : ℕ} {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

lemma var_eq_q (ν : Measure (U m)) [IsProbabilityMeasure ν] (P : U m → X → ℝ)
    (hP0 : ∀ V x, 0 ≤ P V x) (hPc : ∀ x, Continuous (fun V => P V x))
    (hP1 : ∀ V, ∑ x, P V x = 1) {NM : ℕ} (f : (Fin NM → X) → ℝ) :
    var (settingLaw ν P NM) (fun x => f x.2) =
      ∑ b, qw ν P b * f b ^ 2 - (∑ b, qw ν P b * f b) ^ 2 := by
  rw [var_snd_eq ν P hP0 hPc, expect_snd_eq ν P hP0 hPc]
  set mm := ∑ b, qw ν P b * f b with hm
  have hq1 := sum_qw (NM := NM) ν P hPc hP1
  have : ∀ b, qw ν P b * (f b - mm) ^ 2 = qw ν P b * f b ^ 2 - 2 * mm * (qw ν P b * f b) +
      mm ^ 2 * qw ν P b := by intro b; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1,
    ← hm]
  ring

end GenAux

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (nA1 nB NM : ℕ) (ρ : OpAB nA1 nB) (μH ν : Measure (U (dimA nA1 nB))),
      IsDensity ρ → IsHaarProb μH → IsExactDesign μH ν (2 * k) →
      var (ptmeSetting ν ρ NM) (fun x => Lamhat (nB := nB) k x.2) ≤
        C * max (1 / (2 ^ nA1 : ℝ)) (((dimA nA1 nB : ℝ) * (2 ^ nB : ℝ)) ^ k / ((2 ^ nA1 : ℝ) * (NM : ℝ) ^ k)) := by
  obtain ⟨C17, hC17, hS17⟩ := QNonlinSingle.lemma_S17 k hk
  obtain ⟨C19, hC19, hS19⟩ := QNonlinSingle.lemma_S19 k hk
  set K1 : ℝ := (k : ℝ) * (2 ^ k * C19 * (k : ℝ) ^ (2 * k)) with hK1
  have hK1pos : 0 < K1 := by positivity
  refine ⟨C19 + K1 + 2 * C17, by positivity, ?_⟩
  intro nA1 nB NM ρ μH ν hρ hH hν
  haveI := hν.1; haveI := hH.1
  set a : ℝ := (2 ^ nA1 : ℝ) with ha
  set β : ℝ := (2 ^ nB : ℝ) with hβ
  set D : ℝ := (dimA nA1 nB : ℝ) with hDdef
  have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hβ1 : 1 ≤ β := one_le_pow₀ (by norm_num)
  have hD : D = a * β := by simp [hDdef, ha, hβ, dimA]
  have hDpos : 0 < D := by rw [hD]; positivity
  have hDa : a ≤ D := by rw [hD]; nlinarith
  set mx := max (1 / a) ((D * β) ^ k / (a * (NM : ℝ) ^ k)) with hmx
  have hmx1 : 1 / a ≤ mx := le_max_left _ _
  have hmx0 : 0 ≤ mx := le_trans (by positivity) hmx1
  have hdpos : 0 < dimA nA1 nB := by unfold dimA; positivity
  have hP0 : ∀ V x, 0 ≤ ptmeProb ρ V x := fun V x => PTAux.ptmeProb_nonneg ρ hρ V x
  have hPc : ∀ x, Continuous (fun V => ptmeProb ρ V x) := fun x => PTAux.continuous_ptmeProb ρ x
  have hP1 : ∀ V, ∑ x, ptmeProb ρ V x = 1 := fun V => PTAux.sum_ptmeProb ρ hρ V
  have hset : ptmeSetting ν ρ NM = settingLaw ν (ptmeProb ρ) NM := rfl
  by_cases hkNM : k ≤ NM
  swap
  · have hL0 : ∀ b : Fin NM → Fin (2 ^ nA1) × Bool, Lamhat (nB := nB) k b = 0 := by
      intro b; unfold Lamhat; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [hset, GenAux.var_eq_q ν _ hP0 hPc hP1]
    simp only [hL0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, sub_zero]
    have : 0 ≤ C19 + K1 + 2 * C17 := by positivity
    exact mul_nonneg this hmx0
  set q : (Fin NM → Fin (2 ^ nA1) × Bool) → ℝ := fun b => GenAux.qw ν (ptmeProb ρ) b with hq
  have hq0 : ∀ b, 0 ≤ q b := fun b => GenAux.qw_nonneg ν (ptmeProb ρ) hP0 b
  set B : ℝ := (NM.choose k : ℝ) with hB
  have hBpos : 0 < B := by rw [hB]; exact_mod_cast Nat.choose_pos hkNM
  set c : ℝ := B⁻¹ * (D ^ k / ((k.factorial : ℝ) * a)) with hc
  set g : Finset (Fin NM) → (Fin NM → Fin (2 ^ nA1) × Bool) → ℝ := fun S b =>
    (∏ i ∈ S, sgn (b i).2) * (if AllEqualOn (fun i => (b i).1) S then 1 else 0) with hg
  set F : Finset (Fin NM) → Finset (Fin NM) → ℝ := fun S T => ∑ b, q b * (g S b * g T b) with hF
  have hL : ∀ b, Lamhat (nB := nB) k b = c * ∑ S ∈ kSubsets NM k, g S b := fun b => rfl
  -- second moment
  have hE2 : ∑ b, q b * Lamhat (nB := nB) k b ^ 2 =
      c ^ 2 * ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, F S T := by
    simp_rw [hL, mul_pow, sq (∑ S ∈ kSubsets NM k, g S _), Finset.sum_mul_sum]
    simp only [hF, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => Finset.sum_congr rfl (fun b _ => by ring))
  -- F is the pair correlation of Lemma S19
  have hF19 : ∀ S T : Finset (Fin NM), F S T = expect (ptmeSetting ν ρ NM) (fun x =>
      (∏ i ∈ S, sgn (x.2 i).2) * (∏ j ∈ T, sgn (x.2 j).2) *
        (if AllEqualOn (fun i => (x.2 i).1) S then 1 else 0) *
        (if AllEqualOn (fun i => (x.2 i).1) T then 1 else 0)) := by
    intro S T
    have hex := GenAux.expect_snd_eq ν (ptmeProb ρ) hP0 hPc (NM := NM) (fun b =>
      (∏ i ∈ S, sgn (b i).2) * (∏ j ∈ T, sgn (b j).2) *
        (if AllEqualOn (fun i => (b i).1) S then 1 else 0) *
        (if AllEqualOn (fun i => (b i).1) T then 1 else 0))
    rw [hset]
    refine Eq.trans ?_ hex.symm
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [hq, hg]
    ring
  set ζ := zetaPT ρ k with hζ
  set Xd : ℝ := a ^ 2 / D ^ (2 * k) * ((k.factorial : ℝ) * ζ) ^ 2 with hXd
  set Yd : ℝ := C19 * a / D ^ (2 * k) with hYd
  have hXY0 : 0 ≤ Xd + Yd := by positivity
  set Bd : ℕ → ℝ := fun j => C19 * a * β ^ j / D ^ (2 * k - j) with hBd
  -- per-pair bounds
  have hdisj : ∀ S ∈ kSubsets NM k, ∀ T ∈ kSubsets NM k, (S ∩ T).card = 0 → F S T ≤ Xd + Yd := by
    intro S hS T hT h0
    obtain ⟨_, h19b⟩ := hS19 nA1 nB NM ρ μH ν S T (Finset.mem_powersetCard.mp hS).2
      (Finset.mem_powersetCard.mp hT).2 hρ hH hν
    have := h19b h0
    rw [← hF19 S T] at this
    have := (abs_le.mp this).2
    simp only [hXd, hYd, hDdef, ha]
    linarith
  have hover : ∀ S ∈ kSubsets NM k, ∀ T ∈ kSubsets NM k, ∀ j, 1 ≤ j → j ≤ k →
      (S ∩ T).card = j → F S T ≤ Bd j := by
    intro S hS T hT j hj1 hjk hcard
    obtain ⟨h19a, _⟩ := hS19 nA1 nB NM ρ μH ν S T (Finset.mem_powersetCard.mp hS).2
      (Finset.mem_powersetCard.mp hT).2 hρ hH hν
    have := h19a (k - j) (Finset.mem_range.mpr (by omega)) (by omega)
    rw [← hF19 S T] at this
    have e1 : k - (k - j) = j := by omega
    have e2 : k + (k - j) = 2 * k - j := by omega
    rw [e1, e2] at this
    exact le_trans (le_abs_self _) this
  -- sum over T for fixed S
  have hrow : ∀ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, F S T ≤
      B * (Xd + Yd) + ∑ j ∈ Finset.range k,
        ((k.choose (j + 1) * NM.choose (k - (j + 1)) : ℕ) : ℝ) * Bd (j + 1) := by
    intro S hS
    have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hmaps : ∀ T ∈ kSubsets NM k, (S ∩ T).card ∈ Finset.range (k + 1) := by
      intro T _
      rw [Finset.mem_range]
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := T))
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ']
    have hBcard : ((kSubsets NM k).card : ℝ) = B := by
      rw [hB, kSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [add_comm]
    apply add_le_add
    · calc ∑ T ∈ (kSubsets NM k).filter (fun T => (S ∩ T).card = 0), F S T
          ≤ ∑ T ∈ (kSubsets NM k).filter (fun T => (S ∩ T).card = 0), (Xd + Yd) := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            rw [Finset.mem_filter] at hT
            exact hdisj S hS T hT.1 hT.2
        _ = ((kSubsets NM k).filter (fun T => (S ∩ T).card = 0)).card * (Xd + Yd) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ B * (Xd + Yd) := by
            apply mul_le_mul_of_nonneg_right _ hXY0
            rw [← hBcard]
            exact_mod_cast Finset.card_filter_le _ _
    · refine Finset.sum_le_sum (fun j hj => ?_)
      have hjk : j + 1 ≤ k := by rw [Finset.mem_range] at hj; omega
      have hBd0 : 0 ≤ Bd (j + 1) := by simp only [hBd]; positivity
      calc ∑ T ∈ (kSubsets NM k).filter (fun T => (S ∩ T).card = j + 1), F S T
          ≤ ∑ T ∈ (kSubsets NM k).filter (fun T => (S ∩ T).card = j + 1), Bd (j + 1) := by
            refine Finset.sum_le_sum (fun T hT => ?_)
            rw [Finset.mem_filter] at hT
            exact hover S hS T hT.1 (j + 1) (by omega) hjk hT.2
        _ = ((kSubsets NM k).filter (fun T => (S ∩ T).card = j + 1)).card * Bd (j + 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k.choose (j + 1) * NM.choose (k - (j + 1)) : ℕ) : ℝ) * Bd (j + 1) := by
            apply mul_le_mul_of_nonneg_right _ hBd0
            exact_mod_cast S18Aux.card_overlap S hSc (j + 1)
  -- total
  have hBcard : ((kSubsets NM k).card : ℝ) = B := by
    rw [hB, kSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  set Rw : ℝ := B * (Xd + Yd) + ∑ j ∈ Finset.range k,
        ((k.choose (j + 1) * NM.choose (k - (j + 1)) : ℕ) : ℝ) * Bd (j + 1) with hRw
  have htot : ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, F S T ≤ B * Rw := by
    calc ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, F S T ≤ ∑ S ∈ kSubsets NM k, Rw :=
          Finset.sum_le_sum hrow
      _ = B * Rw := by rw [Finset.sum_const, nsmul_eq_mul, hBcard]
  -- evaluate c² B Rw
  have hc2 : c ^ 2 * B * (B * (Xd + Yd)) = ζ ^ 2 + C19 / ((k.factorial : ℝ) ^ 2 * a) := by
    simp only [hc, hXd, hYd]
    rw [show D ^ (2 * k) = (D ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hDk : D ^ k ≠ 0 := pow_ne_zero _ hDpos.ne'
    have ha0 : a ≠ 0 := by positivity
    have hB0 : B ≠ 0 := hBpos.ne'
    field_simp
  have hterm : ∀ j ∈ Finset.range k, c ^ 2 * B *
      (((k.choose (j + 1) * NM.choose (k - (j + 1)) : ℕ) : ℝ) * Bd (j + 1)) ≤
        2 ^ k * C19 * (k : ℝ) ^ (2 * k) * mx := by
    intro j hj
    have hjk : j + 1 ≤ k := by rw [Finset.mem_range] at hj; omega
    set jj := j + 1 with hjj
    have hratio := S18Aux.choose_ratio_real NM k jj (by omega) hkNM hjk
    have hfac : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
    have hNpos : (0:ℝ) < NM := by exact_mod_cast (show 0 < NM by omega)
    have hkc : (k.choose jj : ℝ) ≤ 2 ^ k := by
      have := Nat.choose_le_two_pow k jj
      exact_mod_cast this
    have hkpow : (k : ℝ) ^ (2 * jj) ≤ (k : ℝ) ^ (2 * k) :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ k by omega)) (by omega)
    have hD0' : D ≠ 0 := hDpos.ne'
    have hDexp : D ^ (2 * k - jj) = (D ^ k) ^ 2 / D ^ jj := by
      rw [eq_div_iff (pow_ne_zero _ hD0'), ← pow_add, ← pow_mul]; congr 1; omega
    -- the term equals C(k,jj) * C19 * (C(N,k-jj)/B) * (Dβ)^jj / (k!^2 a)
    have heq : c ^ 2 * B * (((k.choose jj * NM.choose (k - jj) : ℕ) : ℝ) * Bd jj) =
        (k.choose jj : ℝ) * C19 * ((NM.choose (k - jj) : ℝ) / B) * (D * β) ^ jj /
          ((k.factorial : ℝ) ^ 2 * a) := by
      simp only [hc, hBd]
      push_cast
      rw [hDexp]
      have hfac0 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    have hrat : (NM.choose (k - jj) : ℝ) / B ≤ (k : ℝ) ^ (2 * jj) / (NM : ℝ) ^ jj := by
      rw [div_le_div_iff₀ hBpos (by positivity)]
      linarith [hratio]
    have hmxj : (D * β) ^ jj / ((NM : ℝ) ^ jj * a) ≤ mx := by
      rcases le_total 1 ((D * β) / NM) with h1 | h1
      · have : ((D * β) / NM) ^ jj ≤ ((D * β) / NM) ^ k := pow_le_pow_right₀ h1 hjk
        calc (D * β) ^ jj / ((NM : ℝ) ^ jj * a) = ((D * β) / NM) ^ jj / a := by
              rw [div_pow, div_div]
          _ ≤ ((D * β) / NM) ^ k / a := div_le_div_of_nonneg_right this (by positivity)
          _ = (D * β) ^ k / (a * (NM : ℝ) ^ k) := by rw [div_pow, div_div, mul_comm ((NM : ℝ) ^ k) a]
          _ ≤ mx := le_max_right _ _
      · have h0 : 0 ≤ (D * β) / NM := by positivity
        have : ((D * β) / NM) ^ jj ≤ 1 := pow_le_one₀ h0 h1
        calc (D * β) ^ jj / ((NM : ℝ) ^ jj * a) = ((D * β) / NM) ^ jj / a := by
              rw [div_pow, div_div]
          _ ≤ 1 / a := div_le_div_of_nonneg_right this (by positivity)
          _ ≤ mx := hmx1
    have hfac2 : (1:ℝ) ≤ (k.factorial : ℝ) ^ 2 := one_le_pow₀ hfac
    calc (k.choose jj : ℝ) * C19 * ((NM.choose (k - jj) : ℝ) / B) * (D * β) ^ jj /
          ((k.factorial : ℝ) ^ 2 * a)
        ≤ (k.choose jj : ℝ) * C19 * ((NM.choose (k - jj) : ℝ) / B) * (D * β) ^ jj / a := by
          have hnum : 0 ≤ (k.choose jj : ℝ) * C19 * ((NM.choose (k - jj) : ℝ) / B) * (D * β) ^ jj := by
            have h1 : (0:ℝ) ≤ (k.choose jj : ℝ) := Nat.cast_nonneg _
            have h2 : (0:ℝ) ≤ (NM.choose (k - jj) : ℝ) / B := div_nonneg (Nat.cast_nonneg _) hBpos.le
            have h3 : 0 ≤ (D * β) ^ jj := pow_nonneg (mul_nonneg hDpos.le (by linarith)) _
            exact mul_nonneg (mul_nonneg (mul_nonneg h1 hC19.le) h2) h3
          have ha0 : 0 < a := by linarith
          exact div_le_div_of_nonneg_left hnum ha0 (le_mul_of_one_le_left ha0.le hfac2)
      _ ≤ 2 ^ k * C19 * ((k : ℝ) ^ (2 * jj) / (NM : ℝ) ^ jj) * (D * β) ^ jj / a := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul _ hrat (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hkc hC19.le
      _ = 2 ^ k * C19 * (k : ℝ) ^ (2 * jj) * ((D * β) ^ jj / ((NM : ℝ) ^ jj * a)) := by
          ring
      _ ≤ 2 ^ k * C19 * (k : ℝ) ^ (2 * k) * mx := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hkpow (by positivity)) hmxj
            (by positivity) (by positivity)
  have hsumterm : c ^ 2 * B * ∑ j ∈ Finset.range k,
      ((k.choose (j + 1) * NM.choose (k - (j + 1)) : ℕ) : ℝ) * Bd (j + 1) ≤ K1 * mx := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range k, c ^ 2 * B *
          (((k.choose (j + 1) * NM.choose (k - (j + 1)) : ℕ) : ℝ) * Bd (j + 1))
        ≤ ∑ j ∈ Finset.range k, 2 ^ k * C19 * (k : ℝ) ^ (2 * k) * mx := Finset.sum_le_sum hterm
      _ = K1 * mx := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hK1]; ring
  -- second moment bound
  have hE2le : ∑ b, q b * Lamhat (nB := nB) k b ^ 2 ≤
      ζ ^ 2 + C19 / ((k.factorial : ℝ) ^ 2 * a) + K1 * mx := by
    rw [hE2]
    have hc20 : 0 ≤ c ^ 2 := sq_nonneg _
    calc c ^ 2 * ∑ S ∈ kSubsets NM k, ∑ T ∈ kSubsets NM k, F S T ≤ c ^ 2 * (B * Rw) :=
          mul_le_mul_of_nonneg_left htot hc20
      _ = c ^ 2 * B * (B * (Xd + Yd)) + c ^ 2 * B * ∑ j ∈ Finset.range k,
          ((k.choose (j + 1) * NM.choose (k - (j + 1)) : ℕ) : ℝ) * Bd (j + 1) := by
          rw [hRw]; ring
      _ ≤ (ζ ^ 2 + C19 / ((k.factorial : ℝ) ^ 2 * a)) + K1 * mx := by
          rw [hc2]; linarith [hsumterm]
  -- the mean
  have hdes1 : IsExactDesign μH ν k := GenAux.design_le hdpos μH ν k (2 * k) (by omega) hν
  have h17 := hS17 nA1 nB NM ρ μH ν hkNM hρ hH hdes1
  rw [hset, GenAux.expect_snd_eq ν (ptmeProb ρ) hP0 hPc] at h17
  set mm := ∑ b, GenAux.qw ν (ptmeProb ρ) b * Lamhat (nB := nB) k b with hmm
  have hζ1 : |ζ| ≤ 1 := S18Aux.zetaPT_abs_le_one ρ hρ k
  have hmean : ζ ^ 2 - mm ^ 2 ≤ 2 * C17 * mx := by
    have e : ζ ^ 2 - mm ^ 2 = -(2 * ζ * (mm - ζ)) - (mm - ζ) ^ 2 := by ring
    have h1 : -(2 * ζ * (mm - ζ)) ≤ 2 * |ζ| * |mm - ζ| := by
      have := neg_abs_le (2 * ζ * (mm - ζ))
      rw [abs_mul, abs_mul, abs_two] at this
      linarith
    have h2 : |mm - ζ| ≤ C17 / D := h17
    have h3 : C17 / D ≤ C17 * mx := by
      calc C17 / D ≤ C17 / a := div_le_div_of_nonneg_left hC17.le (by positivity) hDa
        _ = C17 * (1 / a) := by ring
        _ ≤ C17 * mx := mul_le_mul_of_nonneg_left hmx1 hC17.le
    have h4 : 2 * |ζ| * |mm - ζ| ≤ 2 * 1 * (C17 * mx) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hζ1 (by norm_num)) (le_trans h2 h3)
        (abs_nonneg _) (by norm_num)
    linarith [sq_nonneg (mm - ζ)]
  -- conclusion
  rw [hset, GenAux.var_eq_q ν _ hP0 hPc hP1]
  have hY : C19 / ((k.factorial : ℝ) ^ 2 * a) ≤ C19 * mx := by
    have hfac1 : (1:ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hfac : (1:ℝ) ≤ (k.factorial : ℝ) ^ 2 := one_le_pow₀ hfac1
    calc C19 / ((k.factorial : ℝ) ^ 2 * a) ≤ C19 / a :=
          div_le_div_of_nonneg_left hC19.le (by linarith) (le_mul_of_one_le_left (by linarith) hfac)
      _ = C19 * (1 / a) := by ring
      _ ≤ C19 * mx := mul_le_mul_of_nonneg_left hmx1 hC19.le
  have hE2le' := hE2le
  simp only [hq] at hE2le'
  calc ∑ b, GenAux.qw ν (ptmeProb ρ) b * Lamhat (nB := nB) k b ^ 2 - mm ^ 2
      ≤ ζ ^ 2 + C19 / ((k.factorial : ℝ) ^ 2 * a) + K1 * mx - mm ^ 2 := by linarith
    _ ≤ (C19 + K1 + 2 * C17) * mx := by linarith [hmean, hY]
