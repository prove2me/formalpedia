-- Prove2me | solution 1 for QNonlinSingle.lemma_S20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:21:26.436921+00:00
-- url     : https://prove2.me/submissions/e0a58a93-7541-49ef-af89-8e3ae9f9a0a9

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_e1.hex_a2.Def_QNonlinSingle_Experiment
import Definitions.hex_4e.hex_f8.Def_QNonlinSingle_CBNE
import Definitions.hex_06.hex_58.Def_QNonlinSingle_PTME
open MeasureTheory Matrix
open scoped ComplexOrder

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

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

theorem main_bound_PT (cc : ℝ) (hcc : 0 < cc) : ∀ t : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (nA1 nB : ℕ) (ρ : OpAB nA1 nB)
    (η : ℝ) (ζh : ℕ → ℝ), IsDensity ρ → 0 < η → η < 1 →
    (∀ k ∈ Finset.Icc 2 t, |ζh k - zetaPT ρ k| ≤ cc * η) →
    ∀ k ∈ Finset.Icc 2 t, |invZeta ζh k - ptMoment ρ k| ≤ C * η := by
  intro t
  induction t with
  | zero => exact ⟨0, le_rfl, fun nA1 nB ρ η ζh _ _ _ _ k hk => by simp only [Finset.mem_Icc] at hk; omega⟩
  | succ t ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    set M : ℝ := 1 + C with hMdef
    set K : ℝ := ((t + 1 : ℕ) : ℝ) * (cc + ((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * C) with hKdef
    refine ⟨max C K, le_max_of_le_left hC0, ?_⟩
    intro nA1 nB ρ η ζh hρ hη0 hη1 hζ k hk
    have hk' := Finset.mem_Icc.1 hk
    have hζ' : ∀ k ∈ Finset.Icc 2 t, |ζh k - zetaPT ρ k| ≤ cc * η := fun k hk2 => by
      apply hζ; simp only [Finset.mem_Icc] at hk2 ⊢; omega
    set σ := partialTransposeB ρ with hσ
    have hσH : σ.IsHermitian := pt_herm ρ hρ.1.1
    have hσtr : σ.trace = 1 := (pt_trace ρ).trans hρ.2
    have hσ2 : (σ ^ 2).trace.re ≤ 1 := by
      rw [hσ, pt_sq]
      have := moment_abs_le ρ hρ 2 (by norm_num)
      exact (le_abs_self _).trans this
    have hmom : ∀ c, 2 ≤ c → |moment σ c| ≤ 1 := moment_abs_le_herm σ hσH hσ2
    have hzσ : ∀ k, zetaPT ρ k = zeta σ k := fun k => zetaPT_eq ρ k
    have hpσ : ∀ k, ptMoment ρ k = moment σ k := fun k => rfl
    by_cases hkt : k ≤ t
    · exact (hC nA1 nB ρ η ζh hρ hη0 hη1 hζ' k (by simp only [Finset.mem_Icc]; omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη0.le)
    · have hk1 : k = t + 1 := by omega
      subst hk1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hη0.le)
      have hk2 : 2 ≤ t + 1 := hk'.1
      have hM1 : 1 ≤ M := by rw [hMdef]; linarith
      set F := (Finset.univ : Finset (Equiv.Perm (Fin (t + 1)))).filter
        (fun π => π.cycleType ≠ {t + 1}) with hF
      -- per-permutation estimate
      have hper : ∀ π ∈ F, |cycWeight (fun j => if j < t + 1 then invZeta ζh j else 0) π -
          cycWeight (fun j => if j < t + 1 then moment σ j else 0) π| ≤
          ((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * (C * η) := by
        intro π hπ
        have hπ' : π.cycleType ≠ {t + 1} := (Finset.mem_filter.1 hπ).2
        have hm1 : moment σ 1 = 1 := by unfold moment; rw [pow_one, hσtr]; simp
        unfold cycWeight
        have h1k : (1 : ℕ) < t + 1 := by omega
        simp only [h1k, if_true, invZeta_one, hm1, one_pow, mul_one]
        have hlt : ∀ c ∈ π.cycleType, c < t + 1 := fun c hc => mem_cycleType_lt π hπ' c hc
        have h2c : ∀ c ∈ π.cycleType, 2 ≤ c := fun c hc => Equiv.Perm.two_le_of_mem_cycleType hc
        have hab : ∀ c ∈ π.cycleType, |(if c < t + 1 then invZeta ζh c else 0) -
            (if c < t + 1 then moment σ c else 0)| ≤ C * η := by
          intro c hc
          rw [if_pos (hlt c hc), if_pos (hlt c hc)]
          rw [← hpσ c]
          exact hC nA1 nB ρ η ζh hρ hη0 hη1 hζ' c (by
            simp only [Finset.mem_Icc]; exact ⟨h2c c hc, by have := hlt c hc; omega⟩)
        have hb : ∀ c ∈ π.cycleType, |(if c < t + 1 then moment σ c else 0)| ≤ 1 := by
          intro c hc
          rw [if_pos (hlt c hc)]
          exact hmom c (h2c c hc)
        have ha : ∀ c ∈ π.cycleType, |(if c < t + 1 then invZeta ζh c else 0)| ≤ M := by
          intro c hc
          have h1 := hab c hc
          have h2 := hb c hc
          have hCη : C * η ≤ C := by nlinarith
          calc |(if c < t + 1 then invZeta ζh c else 0)|
              = |((if c < t + 1 then invZeta ζh c else 0) - (if c < t + 1 then moment σ c else 0)) +
                  (if c < t + 1 then moment σ c else 0)| := by ring_nf
            _ ≤ |(if c < t + 1 then invZeta ζh c else 0) - (if c < t + 1 then moment σ c else 0)| +
                |(if c < t + 1 then moment σ c else 0)| := abs_add_le _ _
            _ ≤ C + 1 := by linarith
            _ = M := by rw [hMdef]; ring
        have hmp := (multiset_prod_diff π.cycleType _ _ (C * η) M hM1 (by positivity) hab ha hb).2
        refine hmp.trans ?_
        have hcard := card_cycleType_le π
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul (by exact_mod_cast hcard) (pow_le_pow_right₀ hM1 hcard) (by positivity)
          (by positivity)
      have hsum : |∑ π ∈ F, (cycWeight (fun j => if j < t + 1 then invZeta ζh j else 0) π -
          cycWeight (fun j => if j < t + 1 then moment σ j else 0) π)| ≤
          ((t + 1).factorial : ℝ) * (((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * (C * η)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum hper).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : F.card ≤ (t + 1).factorial := by
          calc F.card ≤ (Finset.univ : Finset (Equiv.Perm (Fin (t + 1)))).card :=
                Finset.card_filter_le _ _
            _ = (t + 1).factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        exact_mod_cast this
      rw [hpσ, invZeta_ge2 ζh (t + 1) hk2, inv_identity' σ hσH hσtr (t + 1) hk2]
      have hfac : (0 : ℝ) < ((t + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hdiff : (((t + 1 : ℕ) : ℝ) * (ζh (t + 1) - (((t + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, cycWeight (fun j => if j < t + 1 then invZeta ζh j else 0) π)) -
          (((t + 1 : ℕ) : ℝ) * (zeta σ (t + 1) - (((t + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, cycWeight (fun j => if j < t + 1 then moment σ j else 0) π)) =
          ((t + 1 : ℕ) : ℝ) * ((ζh (t + 1) - zeta σ (t + 1)) - (((t + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, (cycWeight (fun j => if j < t + 1 then invZeta ζh j else 0) π -
            cycWeight (fun j => if j < t + 1 then moment σ j else 0) π)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
      have hz := hζ (t + 1) (by simp only [Finset.mem_Icc]; omega)
      rw [hzσ] at hz
      have hterm : |(ζh (t + 1) - zeta σ (t + 1)) - (((t + 1).factorial : ℝ))⁻¹ *
          ∑ π ∈ F, (cycWeight (fun j => if j < t + 1 then invZeta ζh j else 0) π -
            cycWeight (fun j => if j < t + 1 then moment σ j else 0) π)| ≤
          cc * η + ((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * (C * η) := by
        refine (abs_sub _ _).trans (add_le_add hz ?_)
        rw [abs_mul, abs_of_pos (inv_pos.2 hfac)]
        calc (((t + 1).factorial : ℝ))⁻¹ * |∑ π ∈ F, _|
            ≤ (((t + 1).factorial : ℝ))⁻¹ * (((t + 1).factorial : ℝ) *
                (((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * (C * η))) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = ((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * (C * η) := by field_simp
      calc ((t + 1 : ℕ) : ℝ) * |(ζh (t + 1) - zeta σ (t + 1)) - (((t + 1).factorial : ℝ))⁻¹ *
            ∑ π ∈ F, (cycWeight (fun j => if j < t + 1 then invZeta ζh j else 0) π -
              cycWeight (fun j => if j < t + 1 then moment σ j else 0) π)|
          ≤ ((t + 1 : ℕ) : ℝ) * (cc * η + ((t + 1 : ℕ) : ℝ) * M ^ (t + 1) * (C * η)) :=
            mul_le_mul_of_nonneg_left hterm (by positivity)
        _ = K * η := by rw [hKdef]; ring

end S20Aux

open S20Aux

theorem solution (t : ℕ) (ht : 2 ≤ t) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (nA1 nB : ℕ) (ρ : OpAB nA1 nB) (η : ℝ) (ζh : ℕ → ℝ),
      IsDensity ρ → 0 < η → η < 1 →
      (∀ k ∈ Finset.Icc 2 t, |ζh k - zetaPT ρ k| ≤ c * η) →
      ∀ k ∈ Finset.Icc 2 t, |invZeta ζh k - ptMoment ρ k| ≤ C * η := by
  obtain ⟨C, hC0, hC⟩ := main_bound_PT c hc t
  refine ⟨C + 1, by linarith, fun nA1 nB ρ η ζh hρ hη0 hη1 hζ k hk => ?_⟩
  exact (hC nA1 nB ρ η ζh hρ hη0 hη1 hζ k hk).trans (mul_le_mul_of_nonneg_right (by linarith) hη0.le)
