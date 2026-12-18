-- Prove2me | solution 1 for QMA2QuantumSep.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:30:24.739482+00:00
-- url     : https://prove2.me/submissions/514627b4-8817-4189-86ca-71d9bb8fa3b8

import Mathlib
import Definitions.hex_f4.hex_e7.Def_QMA2QuantumSep_Projectors
import Theorems.hex_91.hex_91.Thm_HKOT23_BHH_symmetric_word_function_mem_tensor_span
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Theorems.hex_bd.hex_e4.Thm_QMA2QuantumSep_lemma_4_2

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.longLine false

noncomputable section
open scoped ComplexConjugate Matrix

namespace L43

/-! ## words and monomials -/

section Words
variable {E : Type} [Fintype E] [DecidableEq E]

/-- the multiplicity vector of a word -/
def wm {t : ℕ} (Y : Fin t → E) : E →₀ ℕ := ∑ i, Finsupp.single (Y i) 1

lemma wm_perm {t : ℕ} (Y : Fin t → E) (τ : Equiv.Perm (Fin t)) : wm (Y ∘ τ) = wm Y := by
  unfold wm
  exact Equiv.sum_comp τ (fun i => Finsupp.single (Y i) 1)

lemma prod_word' {t : ℕ} (x : E → ℂ) (Y : Fin t → E) :
    ∏ i, x (Y i) = (wm Y).prod (fun e k => x e ^ k) := by
  induction t with
  | zero => simp [wm]
  | succ t ih =>
    rw [Fin.prod_univ_succ, ih (fun i => Y i.succ)]
    have : wm Y = Finsupp.single (Y 0) 1 + wm (fun i => Y i.succ) := by
      unfold wm; rw [Fin.sum_univ_succ]
    rw [this, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    congr 1
    rw [Finsupp.prod_single_index (by simp)]; simp

lemma prod_word {t : ℕ} (x : E → ℂ) (Y : Fin t → E) :
    ∏ i, x (Y i) = MvPolynomial.eval x (MvPolynomial.monomial (wm Y) 1) := by
  rw [MvPolynomial.eval_monomial, one_mul, prod_word']

lemma wm_degree {t : ℕ} (Y : Fin t → E) : (wm Y).degree = t := by
  induction t with
  | zero => simp [wm]
  | succ t ih =>
    have : wm Y = Finsupp.single (Y 0) 1 + wm (fun i => Y i.succ) := by
      unfold wm; rw [Fin.sum_univ_succ]
    rw [this, map_add, ih, Finsupp.degree_single]; ring

lemma wm_surj (t : ℕ) (s : E →₀ ℕ) (hs : s.degree = t) : ∃ Y : Fin t → E, wm Y = s := by
  induction t generalizing s with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have : s = 0 := by
      rw [Finsupp.degree_eq_zero_iff] at hs; exact hs
    subst this; simp [wm]
  | succ t ih =>
    have hne : s ≠ 0 := by intro h; subst h; simp at hs
    obtain ⟨e, he⟩ : ∃ e, e ∈ s.support := Finsupp.support_nonempty_iff.2 hne
    have hse : 1 ≤ s e := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)
    set s' := s - Finsupp.single e 1
    have hs' : s = Finsupp.single e 1 + s' := by
      ext a; simp only [s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases ha : a = e
      · subst ha; simp; omega
      · simp [Finsupp.single_apply, Ne.symm ha]
    have hdeg : s'.degree = t := by
      have := congrArg Finsupp.degree hs'
      rw [map_add, Finsupp.degree_single, hs] at this; omega
    obtain ⟨Y', hY'⟩ := ih s' hdeg
    refine ⟨Fin.cons e Y', ?_⟩
    unfold wm; rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hs']; congr 1

lemma tensor_rep (t : ℕ) (F : MvPolynomial E ℂ) (hF : F.IsHomogeneous t) :
    ∃ M : (Fin t → E) → ℂ, (∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → E), M (Y ∘ τ) = M Y) ∧
      ∀ x : E → ℂ, MvPolynomial.eval x F = ∑ Y : Fin t → E, M Y * ∏ i, x (Y i) := by
  classical
  let fib : (E →₀ ℕ) → Finset (Fin t → E) := fun s => Finset.univ.filter (fun Y => wm Y = s)
  refine ⟨fun Y => MvPolynomial.coeff (wm Y) F / ((fib (wm Y)).card : ℂ), ?_, ?_⟩
  · intro τ Y; simp only [wm_perm]
  · intro x
    simp_rw [prod_word x]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image wm) (g := wm)
      (fun Y _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    have h2 : ∀ s ∈ Finset.univ.image (wm (t := t)),
        ∑ Y ∈ Finset.univ.filter (fun Y : Fin t → E => wm Y = s),
          MvPolynomial.coeff (wm Y) F / ((fib (wm Y)).card : ℂ) *
            MvPolynomial.eval x (MvPolynomial.monomial (wm Y) 1) =
        MvPolynomial.coeff s F * MvPolynomial.eval x (MvPolynomial.monomial s 1) := by
      intro s hs
      obtain ⟨Y₀, _, hY₀⟩ := Finset.mem_image.1 hs
      have hc : ((fib s).card : ℂ) ≠ 0 := by
        rw [Nat.cast_ne_zero]; exact Finset.card_ne_zero.2 ⟨Y₀, by simp [fib, hY₀]⟩
      rw [Finset.sum_congr rfl (fun Y hY => by rw [(Finset.mem_filter.1 hY).2])]
      rw [Finset.sum_const]
      show ((fib s).card) • _ = _
      rw [nsmul_eq_mul]
      field_simp
    rw [Finset.sum_congr rfl h2]
    conv_lhs => rw [F.as_sum, map_sum]
    have hmono : ∀ s : E →₀ ℕ, MvPolynomial.eval x (MvPolynomial.monomial s (MvPolynomial.coeff s F)) =
        MvPolynomial.coeff s F * MvPolynomial.eval x (MvPolynomial.monomial s 1) := by
      intro s; simp [MvPolynomial.eval_monomial]
    simp_rw [hmono]
    apply Finset.sum_subset
    · intro s hs
      have hdeg : s.degree = t := by
        have := hF (MvPolynomial.mem_support_iff.1 hs)
        rw [← this, Finsupp.degree_eq_weight_one]; rfl
      obtain ⟨Y, hY⟩ := wm_surj t s hdeg
      exact Finset.mem_image.2 ⟨Y, Finset.mem_univ _, hY⟩
    · intro s _ hs
      rw [MvPolynomial.notMem_support_iff.1 hs, zero_mul]

lemma polar (t : ℕ) (N : (Fin t → E) → ℂ)
    (hsym : ∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → E), N (Y ∘ τ) = N Y)
    (h0 : ∀ x : E → ℂ, ∑ Y : Fin t → E, N Y * ∏ i, x (Y i) = 0) : N = 0 := by
  classical
  let Λ : ((Fin t → E) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∑ Y, N Y * g Y
      map_add' := fun g h => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun Y _ => by ring) }
  have hspan := HKOT23.BHH.symmetric_word_function_mem_tensor_span t (fun Y => conj (N Y))
    (fun τ Y => by simp only [hsym])
  have hle : Submodule.span ℂ (Set.range (fun x : E → ℂ => fun w : Fin t → E => ∏ i, x (w i))) ≤
      LinearMap.ker Λ := by
    rw [Submodule.span_le]
    rintro g ⟨x, rfl⟩
    exact h0 x
  have hz : Λ (fun Y => conj (N Y)) = 0 := hle hspan
  have hz' : ∑ Y, (‖N Y‖ ^ 2 : ℝ) = 0 := by
    have : (∑ Y, ((‖N Y‖ ^ 2 : ℝ) : ℂ)) = 0 := by
      rw [← hz]; refine Finset.sum_congr rfl (fun Y _ => ?_)
      rw [Complex.mul_conj']; push_cast; ring
    exact_mod_cast this
  funext Y
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun Y _ => sq_nonneg ‖N Y‖)).1 hz' Y (Finset.mem_univ _)
  simpa using this

lemma eval_smul_hom (t : ℕ) (F : MvPolynomial E ℂ) (hF : F.IsHomogeneous t) (c : ℂ) (y : E → ℂ) :
    MvPolynomial.eval (c • y) F = c ^ t * MvPolynomial.eval y F := by
  obtain ⟨M, _, hM⟩ := tensor_rep t F hF
  rw [hM, hM, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

/-- homogeneous components of an invariant polynomial are invariant -/
lemma hom_invariant (L : ℕ) (G : MvPolynomial E ℂ) (hdeg : G.totalDegree ≤ L) (y₁ y₂ : E → ℂ)
    (h : ∀ c : ℂ, MvPolynomial.eval (c • y₁) G = MvPolynomial.eval (c • y₂) G) (t : ℕ) :
    MvPolynomial.eval y₁ (MvPolynomial.homogeneousComponent t G) =
      MvPolynomial.eval y₂ (MvPolynomial.homogeneousComponent t G) := by
  classical
  by_cases ht : t ≤ L
  · have hsum : ∀ (c : ℂ) (y : E → ℂ), MvPolynomial.eval (c • y) G =
        ∑ i ∈ Finset.range (L + 1), c ^ i * MvPolynomial.eval y (MvPolynomial.homogeneousComponent i G) := by
      intro c y
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      rw [Finset.sum_subset (Finset.range_subset_range.2 (by omega : G.totalDegree + 1 ≤ L + 1))]
      · exact Finset.sum_congr rfl (fun i _ =>
          eval_smul_hom i _ (MvPolynomial.homogeneousComponent_isHomogeneous i G) c y)
      · intro i _ hi
        rw [Finset.mem_range, not_lt] at hi
        rw [MvPolynomial.homogeneousComponent_eq_zero i G (by omega), map_zero]
    let Q : Polynomial ℂ := ∑ i ∈ Finset.range (L + 1),
      Polynomial.C (MvPolynomial.eval y₁ (MvPolynomial.homogeneousComponent i G) -
        MvPolynomial.eval y₂ (MvPolynomial.homogeneousComponent i G)) * Polynomial.X ^ i
    have hQ : Q = 0 := by
      apply Polynomial.funext
      intro c
      simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      have := h c
      rw [hsum, hsum] at this
      rw [← sub_eq_zero.2 this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hc := congrArg (fun P => Polynomial.coeff P t) hQ
    simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_range,
      Polynomial.coeff_zero] at hc
    rw [if_pos (by omega)] at hc
    exact sub_eq_zero.1 hc
  · rw [MvPolynomial.homogeneousComponent_eq_zero t G (by omega), map_zero, map_zero]

end Words

/-! ## conjugation invariance of the coefficient tensor -/

section Conj
variable {R : Type} [Fintype R] [DecidableEq R]

/-- `x ↦ ev (W X Wᴴ)` on entry functions -/
def conjE (W : Matrix R R ℂ) (x : R × R → ℂ) : R × R → ℂ :=
  fun e => ∑ z : R × R, W e.1 z.1 * x z * conj (W e.2 z.2)

def MW {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ) : (Fin t → R × R) → ℂ :=
  fun Z => ∑ Y, M Y * ∏ i, (W (Y i).1 (Z i).1 * conj (W (Y i).2 (Z i).2))

lemma eval_conjE {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ) (x : R × R → ℂ) :
    ∑ Y, M Y * ∏ i, conjE W x (Y i) = ∑ Z, MW W M Z * ∏ i, x (Z i) := by
  unfold conjE MW
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun Z _ => Finset.sum_congr rfl (fun Y _ => ?_))
  rw [mul_assoc]; congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  ring

lemma MW_sym {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ)
    (hsym : ∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → R × R), M (Y ∘ τ) = M Y)
    (τ : Equiv.Perm (Fin t)) (Z : Fin t → R × R) : MW W M (Z ∘ τ) = MW W M Z := by
  unfold MW
  rw [← (Equiv.arrowCongr τ.symm (Equiv.refl (R × R))).sum_comp]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  have hY : (Equiv.arrowCongr τ.symm (Equiv.refl (R × R))) Y = Y ∘ τ := by
    funext i; simp [Equiv.arrowCongr_apply]
  rw [hY, hsym]
  congr 1
  exact Equiv.prod_comp τ (fun i => W (Y i).1 (Z i).1 * conj (W (Y i).2 (Z i).2))

lemma MW_eq {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ)
    (hsym : ∀ (τ : Equiv.Perm (Fin t)) (Y : Fin t → R × R), M (Y ∘ τ) = M Y)
    (hinv : ∀ x : R × R → ℂ, ∑ Y, M Y * ∏ i, conjE W x (Y i) = ∑ Y, M Y * ∏ i, x (Y i)) :
    MW W M = M := by
  have := polar t (fun Z => MW W M Z - M Z)
    (fun τ Z => by simp only [MW_sym W M hsym, hsym])
    (fun x => by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← eval_conjE, hinv, sub_self])
  funext Z
  have h := congrFun this Z
  simp only [Pi.zero_apply, sub_eq_zero] at h
  exact h

def tp (W : Matrix R R ℂ) (t : ℕ) : Matrix (Fin t → R) (Fin t → R) ℂ :=
  fun y z => ∏ i, W (y i) (z i)

def Mm {t : ℕ} (M : (Fin t → R × R) → ℂ) : Matrix (Fin t → R) (Fin t → R) ℂ :=
  fun y y' => M (fun i => (y i, y' i))

lemma sum_split_words {t : ℕ} (f : (Fin t → R × R) → ℂ) :
    ∑ Y, f Y = ∑ y : Fin t → R, ∑ y' : Fin t → R, f (fun i => (y i, y' i)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => R) (fun _ => R)) _ _
    (fun Y => rfl)

lemma MW_mat {t : ℕ} (W : Matrix R R ℂ) (M : (Fin t → R × R) → ℂ) (z z' : Fin t → R) :
    MW W M (fun i => (z i, z' i)) = ((tp W t)ᵀ * Mm M * (tp W t).map conj) z z' := by
  unfold MW
  rw [sum_split_words]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Mm, tp, map_prod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]
  ring

lemma tp_unitary (W : Matrix R R ℂ) (hW : W * Wᴴ = 1) (t : ℕ) :
    (tp W t).map conj * (tp W t)ᵀ = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, tp, map_prod]
  have e1 : ∀ y : Fin t → R, (∏ i, conj (W (u i) (y i))) * ∏ i, W (v i) (y i) =
      ∏ i, (conj (W (u i) (y i)) * W (v i) (y i)) := fun y => (Finset.prod_mul_distrib).symm
  simp_rw [e1]
  rw [show (∑ y : Fin t → R, ∏ i, conj (W (u i) (y i)) * W (v i) (y i)) =
      ∏ i, ∑ r, conj (W (u i) r) * W (v i) r from
      (Fintype.prod_sum (fun i r => conj (W (u i) r) * W (v i) r)).symm]
  have hrow : ∀ a b : R, ∑ r, conj (W a r) * W b r = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hW b) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
    rw [show (∑ r, conj (W a r) * W b r) = ∑ r, W b r * star (W a r) from
      Finset.sum_congr rfl (fun r _ => by rw [mul_comm]; rfl), this]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hrow]
  rw [Finset.prod_ite_zero, Matrix.one_apply, Finset.prod_const_one]
  congr 1
  apply propext
  simp only [Finset.mem_univ, true_implies, funext_iff]

lemma comm_of_MW {t : ℕ} (W : Matrix R R ℂ) (hW : W * Wᴴ = 1) (M : (Fin t → R × R) → ℂ)
    (hM : MW W M = M) : Mm M * tp (W.map conj) t = tp (W.map conj) t * Mm M := by
  have h1 : (tp W t)ᵀ * Mm M * (tp W t).map conj = Mm M := by
    ext z z'
    rw [← MW_mat, hM]; rfl
  have h2 := tp_unitary W hW t
  have htp : tp (W.map conj) t = (tp W t).map conj := by
    ext y z; simp [tp, map_prod]
  rw [htp]
  calc Mm M * (tp W t).map conj = ((tp W t).map conj * (tp W t)ᵀ) * Mm M * (tp W t).map conj := by
        rw [h2, Matrix.one_mul]
    _ = (tp W t).map conj * ((tp W t)ᵀ * Mm M * (tp W t).map conj) := by
        simp only [Matrix.mul_assoc]
    _ = (tp W t).map conj * Mm M := by rw [h1]

end Conj

/-! ## the commutant of `U^{⊗t} ⊗ V^{⊗t}` -/

section Comm
open IncoherentPurity.Adaptive

variable {D t : ℕ}

abbrev Wd (D t : ℕ) := Fin t → Fin D

lemma tensorPower_one : tensorPower (1 : Matrix (Fin D) (Fin D) ℂ) t = 1 := by
  ext y z
  simp only [tensorPower, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · have : ∃ i, y i ≠ z i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨i, hi⟩ := this
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem commutant_UV (N : Matrix (Wd D t × Wd D t) (Wd D t × Wd D t) ℂ)
    (hN : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      N * Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) =
        Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) * N) :
    N ∈ Submodule.span ℂ (Set.range (fun p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t) =>
      Matrix.kroneckerMap (· * ·) (permutationOp D t p.1) (permutationOp D t p.2))) := by
  classical
  set P := permutationOp D t
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ P
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  set w := P ∘ a
  -- blocks
  let blk : Wd D t → Wd D t → Matrix (Wd D t) (Wd D t) ℂ := fun β β' α α' => N (α, β) (α', β')
  have hblkP : ∀ β β', blk β β' ∈ Submodule.span ℂ (Set.range w) := by
    intro β β'
    rw [hsp]
    apply HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span
    intro U
    have h := hN U.val U.2 1 (one_mem _)
    rw [tensorPower_one] at h
    ext α α''
    have := congrFun (congrFun h (α, β)) (α'', β')
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at this
    show ∑ x, tensorPower U.val t α x * N (x, β) (α'', β') =
      ∑ x, N (α, β) (x, β') * tensorPower U.val t x α''
    exact this.symm
  let blkS : Wd D t → Wd D t → Submodule.span ℂ (Set.range w) := fun β β' => ⟨blk β β', hblkP β β'⟩
  let c : Wd D t → Wd D t → κ →₀ ℂ := fun β β' => hli.repr (blkS β β')
  have hrep : ∀ β β', blk β β' = ∑ k, c β β' k • w k := by
    intro β β'
    have := hli.linearCombination_repr (blkS β β')
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype] at this
    · exact this.symm
    · intro i; simp
  let C : κ → Matrix (Wd D t) (Wd D t) ℂ := fun k β β' => c β β' k
  have hC : ∀ k, C k ∈ Submodule.span ℂ (Set.range P) := by
    intro k
    apply HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span
    intro V
    have h := hN 1 (one_mem _) V.val V.2
    rw [tensorPower_one] at h
    have heq : ∀ β β'', ∑ β', tensorPower V.val t β' β'' • blkS β β' =
        ∑ β', tensorPower V.val t β β' • blkS β' β'' := by
      intro β β''
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, blkS]
      ext α α''
      have := congrFun (congrFun h (α, β)) (α'', β'')
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blk]
      show ∑ x, tensorPower V.val t x β'' * N (α, β) (α'', x) =
        ∑ x, tensorPower V.val t β x * N (α, x) (α'', β'')
      rw [show (∑ x, tensorPower V.val t x β'' * N (α, β) (α'', x)) =
        ∑ x, N (α, β) (α'', x) * tensorPower V.val t x β'' from
        Finset.sum_congr rfl (fun x _ => mul_comm _ _), this]
    ext β β''
    have := congrArg (fun f => f k) (congrArg hli.repr (heq β β''))
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at this
    show ∑ x, tensorPower V.val t β x * (hli.repr (blkS x β'')) k =
      ∑ x, (hli.repr (blkS β x)) k * tensorPower V.val t x β''
    rw [← this]
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  choose γ hγ using fun k => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hC k)
  have hNsum : N = ∑ k, ∑ σ, γ k σ • Matrix.kroneckerMap (· * ·) (P (a k)) (P σ) := by
    ext ⟨α, β⟩ ⟨α', β'⟩
    have h1 := congrFun (congrFun (hrep β β') α) α'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
    show blk β β' α α' = _
    rw [h1]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h2 := congrFun (congrFun (hγ k) β) β'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h2
    rw [show c β β' k = C k β β' from rfl, ← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp only [w, Function.comp]
    ring
  rw [hNsum]
  refine Submodule.sum_mem _ (fun k _ => Submodule.sum_mem _ (fun σ _ => ?_))
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a k, σ), rfl⟩)

end Comm

/-! ## the first fundamental theorem for local-unitary invariants -/

section FFT
open IncoherentPurity.Adaptive QMA2QuantumSep

variable {D : ℕ}

abbrev ED (D : ℕ) := (Fin D × Fin D) × (Fin D × Fin D)

def ev (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : ED D → ℂ := fun e => X e.1 e.2

lemma conjE_ev (U V : Matrix (Fin D) (Fin D) ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    conjE (Matrix.kroneckerMap (· * ·) U V) (ev X) = ev (luConj U V X) := by
  funext e
  unfold conjE ev luConj
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

lemma map_conj_mul_conjTranspose (U : Matrix (Fin D) (Fin D) ℂ) (hU : U * Uᴴ = 1) :
    U.map conj * (U.map conj)ᴴ = 1 := by
  ext i j
  have := congrFun (congrFun hU i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at this ⊢
  have h2 : ∑ k, conj (U i k) * star (conj (U j k)) = conj (∑ k, U i k * star (U j k)) := by
    rw [map_sum]; exact Finset.sum_congr rfl (fun k _ => by simp)
  rw [h2, this]
  simp [Matrix.one_apply]

lemma kron_unitary (U V : Matrix (Fin D) (Fin D) ℂ) (hU : U * Uᴴ = 1) (hV : V * Vᴴ = 1) :
    Matrix.kroneckerMap (· * ·) U V * (Matrix.kroneckerMap (· * ·) U V)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one]

lemma kron_map_conj (U V : Matrix (Fin D) (Fin D) ℂ) :
    (Matrix.kroneckerMap (· * ·) U V).map conj =
      Matrix.kroneckerMap (· * ·) (U.map conj) (V.map conj) := by
  ext a b; simp [Matrix.kroneckerMap_apply]

def eW (D t : ℕ) : (Fin t → Fin D × Fin D) ≃ (Fin t → Fin D) × (Fin t → Fin D) :=
  Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Fin D) (fun _ => Fin D)

lemma tp_kron (t : ℕ) (U V : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.reindex (eW D t) (eW D t) (tp (Matrix.kroneckerMap (· * ·) U V) t) =
      Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) := by
  ext ⟨α, β⟩ ⟨α', β'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tp, tensorPower,
    Matrix.kroneckerMap_apply, eW, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk,
    Finset.prod_mul_distrib]

lemma perm_sum (t : ℕ) (π σ : Equiv.Perm (Fin t)) (y : Fin t → Fin D × Fin D)
    (f : (Fin t → Fin D × Fin D) → ℂ) :
    ∑ y', permutationOp D t π (fun i => (y i).1) (fun i => (y' i).1) *
      permutationOp D t σ (fun i => (y i).2) (fun i => (y' i).2) * f y' =
      f (fun i => ((y (π i)).1, (y (σ i)).2)) := by
  classical
  set y₀ : Fin t → Fin D × Fin D := fun i => ((y (π i)).1, (y (σ i)).2)
  have key : ∀ y', permutationOp D t π (fun i => (y i).1) (fun i => (y' i).1) *
      permutationOp D t σ (fun i => (y i).2) (fun i => (y' i).2) = if y' = y₀ then 1 else 0 := by
    intro y'
    simp only [permutationOp]
    by_cases h : y' = y₀
    · subst h
      rw [if_pos, if_pos, if_pos rfl, mul_one]
      · funext i; simp [y₀]
      · funext i; simp [y₀]
    · rw [if_neg h]
      by_cases h1 : (fun i => (y i).1) = (fun i => (y' i).1) ∘ ⇑π.symm
      · by_cases h2 : (fun i => (y i).2) = (fun i => (y' i).2) ∘ ⇑σ.symm
        · exfalso; apply h
          funext j
          have e1 := congrFun h1 (π j)
          have e2 := congrFun h2 (σ j)
          simp only [Function.comp, Equiv.symm_apply_apply] at e1 e2
          simp only [y₀]
          exact Prod.ext e1.symm e2.symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  simp_rw [key, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

theorem fft_hom (t : ℕ) (F : MvPolynomial (ED D) ℂ) (hF : F.IsHomogeneous t)
    (hinv : ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ), ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (ev (luConj U V X)) F = MvPolynomial.eval (ev X) F) :
    ∃ c : Equiv.Perm (Fin t) × Equiv.Perm (Fin t) → ℂ, ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      MvPolynomial.eval (ev X) F = ∑ p, c p * jInv p.1.symm p.2.symm X := by
  classical
  obtain ⟨M, hsym, hM⟩ := tensor_rep t F hF
  have hMW : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      MW (Matrix.kroneckerMap (· * ·) U V) M = M := by
    intro U hU V hV
    apply MW_eq _ M hsym
    intro x
    rw [← hM, ← hM]
    have hx : x = ev (Matrix.of fun r c => x (r, c)) := by funext e; rfl
    rw [hx, conjE_ev, hinv _ U hU V hV]
  have hcomm : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      Mm M * tp (Matrix.kroneckerMap (· * ·) U V) t = tp (Matrix.kroneckerMap (· * ·) U V) t * Mm M := by
    intro U hU V hV
    have hU' : U.map conj * (U.map conj)ᴴ = 1 :=
      map_conj_mul_conjTranspose U (Matrix.mem_unitaryGroup_iff.1 hU)
    have hV' : V.map conj * (V.map conj)ᴴ = 1 :=
      map_conj_mul_conjTranspose V (Matrix.mem_unitaryGroup_iff.1 hV)
    have hUmem : U.map conj ∈ Matrix.unitaryGroup (Fin D) ℂ := Matrix.mem_unitaryGroup_iff.2 hU'
    have hVmem : V.map conj ∈ Matrix.unitaryGroup (Fin D) ℂ := Matrix.mem_unitaryGroup_iff.2 hV'
    have h := comm_of_MW _ (kron_unitary _ _ hU' hV') M (hMW _ hUmem _ hVmem)
    rw [kron_map_conj] at h
    have e1 : (U.map conj).map conj = U := by ext; simp
    have e2 : (V.map conj).map conj = V := by ext; simp
    rw [e1, e2] at h
    exact h
  set N := Matrix.reindex (eW D t) (eW D t) (Mm M) with hNdef
  have hN : ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
      N * Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) =
        Matrix.kroneckerMap (· * ·) (tensorPower U t) (tensorPower V t) * N := by
    intro U hU V hV
    rw [← tp_kron, hNdef, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, hcomm U hU V hV]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (commutant_UV N hN)
  refine ⟨c, fun X => ?_⟩
  rw [hM, sum_split_words]
  have hMm : ∀ y y' : Fin t → Fin D × Fin D, M (fun i => (y i, y' i)) =
      ∑ p, c p * (permutationOp D t p.1 (eW D t y).1 (eW D t y').1 *
        permutationOp D t p.2 (eW D t y).2 (eW D t y').2) := by
    intro y y'
    have h2 := congrFun (congrFun hc (eW D t y)) (eW D t y')
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply] at h2
    rw [h2]
    simp only [hNdef, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rfl
  simp only [hMm, Finset.sum_mul]
  calc _ = ∑ y : Fin t → Fin D × Fin D, ∑ p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t),
        ∑ y' : Fin t → Fin D × Fin D, c p * (permutationOp D t p.1 (eW D t y).1 (eW D t y').1 *
          permutationOp D t p.2 (eW D t y).2 (eW D t y').2) * ∏ i, ev X (y i, y' i) :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = ∑ p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t), ∑ y : Fin t → Fin D × Fin D,
        ∑ y' : Fin t → Fin D × Fin D, c p * (permutationOp D t p.1 (eW D t y).1 (eW D t y').1 *
          permutationOp D t p.2 (eW D t y).2 (eW D t y').2) * ∏ i, ev X (y i, y' i) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        unfold jInv
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have := perm_sum t p.1 p.2 y (fun y' => ∏ i, ev X (y i, y' i))
        beta_reduce at this
        simp only [Equiv.symm_symm]
        rw [show (∏ i, X (y i) ((y (p.1 i)).1, (y (p.2 i)).2)) =
          ∏ i, ev X (y i, ((y (p.1 i)).1, (y (p.2 i)).2)) from rfl]
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y' _ => ?_)
        simp only [eW, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk]
        ring

lemma luConj_smul (U V : Matrix (Fin D) (Fin D) ℂ) (c : ℂ) (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    luConj U V (c • X) = c • luConj U V X := by
  unfold luConj; rw [Matrix.mul_smul, Matrix.smul_mul]

theorem fft_all (L : ℕ) (G : MvPolynomial (ED D) ℂ) (hdeg : G.totalDegree ≤ L)
    (hinv : ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ), ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (ev (luConj U V X)) G = MvPolynomial.eval (ev X) G) :
    ∃ c : (t : ℕ) → Equiv.Perm (Fin t) × Equiv.Perm (Fin t) → ℂ,
      ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
        MvPolynomial.eval (ev X) G = ∑ t ∈ Finset.range (L + 1), ∑ p, c t p * jInv p.1.symm p.2.symm X := by
  classical
  have hcomp : ∀ t, ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ), ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ,
      ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (ev (luConj U V X)) (MvPolynomial.homogeneousComponent t G) =
          MvPolynomial.eval (ev X) (MvPolynomial.homogeneousComponent t G) := by
    intro t X U hU V hV
    apply hom_invariant L G hdeg
    intro c
    have e1 : c • ev (luConj U V X) = ev (luConj U V (c • X)) := by
      rw [luConj_smul]; funext e; rfl
    have e2 : c • ev X = ev (c • X) := by funext e; rfl
    rw [e1, e2, hinv _ U hU V hV]
  choose c hc using fun t => fft_hom t (MvPolynomial.homogeneousComponent t G)
    (MvPolynomial.homogeneousComponent_isHomogeneous t G) (hcomp t)
  refine ⟨c, fun X => ?_⟩
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
  rw [map_sum, Finset.sum_subset (Finset.range_subset_range.2 (by omega : G.totalDegree + 1 ≤ L + 1))]
  · exact Finset.sum_congr rfl (fun t _ => hc t X)
  · intro t _ ht
    rw [Finset.mem_range, not_lt] at ht
    rw [MvPolynomial.homogeneousComponent_eq_zero t G (by omega), map_zero]

end FFT

/-! ## padding -/

section Pad
open QMA2QuantumSep

variable {d D : ℕ}

def ιd (hdD : d * d ≤ D) (k : Fin d × Fin d) : Fin D :=
  ⟨k.1.val * d + k.2.val, by
    have h1 := k.1.isLt; have h2 := k.2.isLt
    calc k.1.val * d + k.2.val < k.1.val * d + d := by omega
      _ = (k.1.val + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ h1
      _ ≤ D := hdD⟩

lemma embedIdx_ιd (hdD : d * d ≤ D) (k : Fin d × Fin d) : embedIdx d D (ιd hdD k) = some k := by
  have h1 := k.1.isLt; have h2 := k.2.isLt
  have hlt : k.1.val * d + k.2.val < d * d := by
    calc k.1.val * d + k.2.val < k.1.val * d + d := by omega
      _ = (k.1.val + 1) * d := by ring
      _ ≤ d * d := Nat.mul_le_mul_right _ h1
  have hd : 0 < d := by omega
  unfold embedIdx ιd
  simp only [hlt, dif_pos]
  congr 1
  ext
  · simp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt h2, zero_add]
  · simp only; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

lemma embedIdx_some (hdD : d * d ≤ D) (i : Fin D) (k : Fin d × Fin d) (h : embedIdx d D i = some k) :
    i = ιd hdD k := by
  unfold embedIdx at h
  split_ifs at h with hlt
  simp only [Option.some.injEq] at h
  subst h
  ext
  simp only [ιd]
  exact (Nat.div_add_mod' (i : ℕ) d).symm

lemma embedIdx_none (hdD : d * d ≤ D) (i : Fin D) (h : i ∉ Set.range (ιd hdD)) :
    embedIdx d D i = none := by
  cases hk : embedIdx d D i with
  | none => rfl
  | some k => exact absurd ⟨k, (embedIdx_some hdD i k hk).symm⟩ h

lemma ιd_inj (hdD : d * d ≤ D) : Function.Injective (ιd hdD) := by
  intro k k' h
  have := congrArg (embedIdx d D) h
  rw [embedIdx_ιd, embedIdx_ιd] at this
  exact Option.some.inj this

lemma padOp_emb (hdD : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (a b a' b' : Fin d × Fin d) :
    padOp d D X (ιd hdD a, ιd hdD b) (ιd hdD a', ιd hdD b') = X (a, b) (a', b') := by
  unfold padOp
  rw [embedIdx_ιd, embedIdx_ιd, embedIdx_ιd, embedIdx_ιd]

lemma padOp_zero_row (hdD : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hx : ¬ (x.1 ∈ Set.range (ιd hdD) ∧ x.2 ∈ Set.range (ιd hdD))) :
    padOp d D X x y = 0 := by
  unfold padOp
  rw [not_and_or] at hx
  rcases hx with h | h
  · rw [embedIdx_none hdD _ h]
  · rw [embedIdx_none hdD _ h]
    cases embedIdx d D x.1 <;> rfl

lemma padOp_zero_col (hdD : d * d ≤ D)
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (x y : Fin D × Fin D) (hy : ¬ (y.1 ∈ Set.range (ιd hdD) ∧ y.2 ∈ Set.range (ιd hdD))) :
    padOp d D X x y = 0 := by
  unfold padOp
  rw [not_and_or] at hy
  rcases hy with h | h
  · rw [embedIdx_none hdD _ h]
    cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> rfl
  · rw [embedIdx_none hdD _ h]
    cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> cases embedIdx d D y.1 <;> rfl

lemma jInv_pad (hdD : d * d ≤ D) {t : ℕ} (π σ : Equiv.Perm (Fin t))
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) :
    jInv π σ (padOp d D X) = jInv π σ X := by
  classical
  unfold jInv
  symm
  apply Fintype.sum_of_injective (fun y' : Fin t → (Fin d × Fin d) × (Fin d × Fin d) =>
    fun i => (ιd hdD (y' i).1, ιd hdD (y' i).2))
  · intro y₁ y₂ h
    funext i
    have := congrFun h i
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (ιd_inj hdD this.1) (ιd_inj hdD this.2)
  · intro y hy
    have : ∃ i, ¬ ((y i).1 ∈ Set.range (ιd hdD) ∧ (y i).2 ∈ Set.range (ιd hdD)) := by
      by_contra hc
      push Not at hc
      apply hy
      choose f hf using fun i => (hc i).1
      choose g hg using fun i => (hc i).2
      exact ⟨fun i => (f i, g i), funext fun i => Prod.ext (hf i) (hg i)⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (padOp_zero_row hdD X _ _ hi)
  · intro y'
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [padOp_emb]

lemma jInv_prod {t : ℕ} (π σ : Equiv.Perm (Fin t)) (ψ ϕ : Fin D → ℂ) (hψ : IsUnitVec ψ)
    (hϕ : IsUnitVec ϕ) : jInv π σ (prodProj ψ ϕ) = 1 := by
  classical
  unfold jInv prodProj
  have e1 : ∀ y : Fin t → Fin D × Fin D,
      ∏ i, (ψ (y i).1 * star (ψ (y (π.symm i)).1) * (ϕ (y i).2 * star (ϕ (y (σ.symm i)).2))) =
        ∏ i, ((Complex.normSq (ψ (y i).1) : ℂ) * (Complex.normSq (ϕ (y i).2) : ℂ)) := by
    intro y
    have h1 : ∏ i, star (ψ (y (π.symm i)).1) = ∏ i, star (ψ (y i).1) :=
      Equiv.prod_comp π.symm (fun i => star (ψ (y i).1))
    have h2 : ∏ i, star (ϕ (y (σ.symm i)).2) = ∏ i, star (ϕ (y i).2) :=
      Equiv.prod_comp σ.symm (fun i => star (ϕ (y i).2))
    simp only [Finset.prod_mul_distrib, h1, h2]
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    simp only [Complex.star_def] <;> ring
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun (i : Fin t) (z : Fin D × Fin D) =>
    (Complex.normSq (ψ z.1) : ℂ) * (Complex.normSq (ϕ z.2) : ℂ))]
  have : ∑ z : Fin D × Fin D, (Complex.normSq (ψ z.1) : ℂ) * (Complex.normSq (ϕ z.2) : ℂ) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have h1 : (∑ a, (Complex.normSq (ψ a) : ℂ)) = 1 := by exact_mod_cast hψ
    have h2 : (∑ b, (Complex.normSq (ϕ b) : ℂ)) = 1 := by exact_mod_cast hϕ
    rw [h2, ← Finset.sum_mul, h1, one_mul]
  rw [this, Finset.prod_const_one]

lemma piPlus_one_apply (p p' : (Fin 1 × Fin 1) × (Fin 1 × Fin 1)) : piPlus 1 p p' = 1 := by
  unfold piPlus symProj
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have : ∀ π : Equiv.Perm (Fin 4), permOp 1 4 π (split4 p) (split4 p') = 1 := by
    intro π; unfold permOp; rw [if_pos (Subsingleton.elim _ _)]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num [Nat.factorial]

lemma jInv_piPlus_one {t : ℕ} (π σ : Equiv.Perm (Fin t)) : jInv π σ (piPlus 1) = 1 := by
  unfold jInv
  simp only [piPlus_one_apply, Finset.prod_const_one, Finset.sum_const, Finset.card_univ]
  have : Fintype.card (Fin t → (Fin 1 × Fin 1) × (Fin 1 × Fin 1)) = 1 := by
    rw [Fintype.card_fun]; simp
  rw [this]; simp

lemma padOp_conjTranspose
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) :
    (padOp d D X)ᴴ = padOp d D Xᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, padOp]
  cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> cases embedIdx d D y.1 <;>
    cases embedIdx d D y.2 <;> simp [Matrix.conjTranspose_apply]

lemma padOp_real
    (X : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ)
    (hX : ∀ i j, (X i j).im = 0) (x y : Fin D × Fin D) : (padOp d D X x y).im = 0 := by
  simp only [padOp]
  cases embedIdx d D x.1 <;> cases embedIdx d D x.2 <;> cases embedIdx d D y.1 <;>
    cases embedIdx d D y.2 <;> simp [hX]

lemma padOp_mul (hdD : d * d ≤ D)
    (X Y : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ) :
    padOp d D X * padOp d D Y = padOp d D (X * Y) := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  by_cases hx : x.1 ∈ Set.range (ιd hdD) ∧ x.2 ∈ Set.range (ιd hdD)
  · by_cases hz : z.1 ∈ Set.range (ιd hdD) ∧ z.2 ∈ Set.range (ιd hdD)
    · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      obtain ⟨⟨a'', ha''⟩, ⟨b'', hb''⟩⟩ := hz
      have hx' : x = (ιd hdD a, ιd hdD b) := Prod.ext ha.symm hb.symm
      have hz' : z = (ιd hdD a'', ιd hdD b'') := Prod.ext ha''.symm hb''.symm
      rw [hx', hz', padOp_emb, Matrix.mul_apply]
      symm
      apply Fintype.sum_of_injective (fun k : (Fin d × Fin d) × (Fin d × Fin d) =>
        (ιd hdD k.1, ιd hdD k.2))
      · intro k k' h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (ιd_inj hdD h.1) (ιd_inj hdD h.2)
      · intro y hy
        have : ¬ (y.1 ∈ Set.range (ιd hdD) ∧ y.2 ∈ Set.range (ιd hdD)) := by
          rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
          exact hy ⟨(k1, k2), Prod.ext hk1 hk2⟩
        rw [padOp_zero_col hdD X _ _ this, zero_mul]
      · intro k
        rw [padOp_emb, padOp_emb]
    · rw [padOp_zero_col hdD _ _ _ hz]
      exact Finset.sum_eq_zero (fun y _ => by rw [padOp_zero_col hdD Y _ _ hz, mul_zero])
  · rw [padOp_zero_row hdD _ _ _ hx]
    exact Finset.sum_eq_zero (fun y _ => by rw [padOp_zero_row hdD X _ _ hx, zero_mul])

end Pad

/-! ## projector facts -/

section Proj
open QMA2QuantumSep

variable {d k : ℕ}

lemma permOp_mul (π ρ : Equiv.Perm (Fin k)) : permOp d k π * permOp d k ρ = permOp d k (π * ρ) := by
  classical
  ext x z
  simp only [Matrix.mul_apply, permOp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rfl

lemma permOp_conjTranspose (π : Equiv.Perm (Fin k)) : (permOp d k π)ᴴ = permOp d k π⁻¹ := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, permOp]
  have : (y ∘ π = x) ↔ (x ∘ ⇑(π⁻¹) = y) := by
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  by_cases h : y ∘ π = x
  · rw [if_pos h, if_pos (this.1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]; simp

/-- a character-weighted symmetrizer -/
def symz (d k : ℕ) (s : Equiv.Perm (Fin k) → ℂ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  (1 / (Nat.factorial k : ℂ)) • ∑ π : Equiv.Perm (Fin k), s π • permOp d k π

lemma symz_idem (s : Equiv.Perm (Fin k) → ℂ) (hs : ∀ π ρ, s (π * ρ) = s π * s ρ) :
    symz d k s * symz d k s = symz d k s := by
  unfold symz
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, permOp_mul, smul_smul]
  have key : ∀ π : Equiv.Perm (Fin k), ∑ ρ, (s π * s ρ) • permOp d k (π * ρ) =
      ∑ τ, s τ • permOp d k τ := by
    intro π
    simp_rw [← hs]
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => s τ • permOp d k τ)
  simp_rw [key]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : (Nat.factorial k : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  field_simp

lemma symz_herm (s : Equiv.Perm (Fin k) → ℂ) (hr : ∀ π, star (s π) = s π)
    (hi : ∀ π, s π⁻¹ = s π) : (symz d k s)ᴴ = symz d k s := by
  unfold symz
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp_rw [Matrix.conjTranspose_smul, permOp_conjTranspose, hr]
  congr 1
  · simp
  · rw [← (Equiv.inv (Equiv.Perm (Fin k))).sum_comp]
    · refine Finset.sum_congr rfl (fun π _ => ?_)
      simp [hi]
    · intro a _; exact Finset.mem_coe.2 (Finset.mem_univ a)

lemma symz_real (s : Equiv.Perm (Fin k) → ℂ) (hr : ∀ π, (s π).im = 0) (x y : Fin k → Fin d) :
    (symz d k s x y).im = 0 := by
  unfold symz
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.mul_im, Complex.im_sum,
    Complex.re_sum]
  have h1 : (1 / (Nat.factorial k : ℂ)).im = 0 := by
    rw [one_div, Complex.inv_im]; simp
  rw [h1, zero_mul, add_zero]
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero (fun π _ => ?_)
  have hp : (permOp d k π x y).im = 0 := by unfold permOp; split_ifs <;> simp
  rw [hp, hr π]; ring

lemma antiProj_eq : antiProj d k = symz d k (fun π => ((Equiv.Perm.sign π : ℤ) : ℂ)) := rfl

lemma symProj_eq : symProj d k = symz d k (fun _ => 1) := by
  unfold symProj symz; simp

def e4 (d : ℕ) : ((Fin d × Fin d) × (Fin d × Fin d)) ≃ (Fin 4 → Fin d) where
  toFun := split4
  invFun := fun x => ((x 0, x 1), (x 2, x 3))
  left_inv := fun p => by simp [split4]
  right_inv := fun x => by funext i; fin_cases i <;> rfl

lemma piMinus_eq : piMinus d = (antiProj d 4).submatrix (e4 d) (e4 d) := rfl
lemma piPlus_eq : piPlus d = (symProj d 4).submatrix (e4 d) (e4 d) := rfl

lemma sub_herm {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ κ ℂ) (e : ι ≃ κ) (h : Aᴴ = A) :
    (A.submatrix e e)ᴴ = A.submatrix e e := by
  rw [Matrix.conjTranspose_submatrix, h]

lemma sub_idem {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) (e : ι ≃ κ) (h : A * A = A) :
    A.submatrix e e * A.submatrix e e = A.submatrix e e := by
  rw [Matrix.submatrix_mul_equiv, h]

lemma piMinus_herm : (piMinus d)ᴴ = piMinus d := by
  rw [piMinus_eq]; apply sub_herm
  rw [antiProj_eq]; apply symz_herm
  · intro π; simp
  · intro π; simp
lemma piMinus_idem : piMinus d * piMinus d = piMinus d := by
  rw [piMinus_eq]; apply sub_idem
  rw [antiProj_eq]; apply symz_idem
  intro π ρ; simp
lemma piMinus_real (x y : (Fin d × Fin d) × (Fin d × Fin d)) : (piMinus d x y).im = 0 := by
  rw [piMinus_eq, Matrix.submatrix_apply, antiProj_eq]; apply symz_real
  intro π; simp
lemma piPlus_herm : (piPlus d)ᴴ = piPlus d := by
  rw [piPlus_eq]; apply sub_herm
  rw [symProj_eq]; apply symz_herm
  · intro π; simp
  · intro π; simp
lemma piPlus_idem : piPlus d * piPlus d = piPlus d := by
  rw [piPlus_eq]; apply sub_idem
  rw [symProj_eq]; apply symz_idem
  intro π ρ; simp
lemma piPlus_real (x y : (Fin d × Fin d) × (Fin d × Fin d)) : (piPlus d x y).im = 0 := by
  rw [piPlus_eq, Matrix.submatrix_apply, symProj_eq]; apply symz_real
  intro π; simp

end Proj

end L43

open QMA2QuantumSep

theorem solution (D L : ℕ) (G : MvPolynomial ((Fin D × Fin D) × (Fin D × Fin D)) ℂ)
    (hdeg : G.totalDegree ≤ L)
    (hinv : ∀ (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      ∀ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∀ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
        MvPolynomial.eval (fun e => luConj U V X e.1 e.2) G = MvPolynomial.eval (fun e => X e.1 e.2) G)
    (hreal : ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ, X.IsHermitian → X * X = X →
      (∀ i j, (X i j).im = 0) → (MvPolynomial.eval (fun e => X e.1 e.2) G).im = 0) :
    ∃ g : Polynomial ℝ, g.natDegree ≤ 4 * L ∧
      (∀ d : ℕ, 4 ≤ d → d * d ≤ D →
        ((g.eval (d : ℝ) : ℝ) : ℂ) = MvPolynomial.eval (fun e => padOp d D (piMinus d) e.1 e.2) G) ∧
      (∀ d : ℕ, 1 ≤ d → d * d ≤ D →
        ((g.eval (-(d : ℝ)) : ℝ) : ℂ) = MvPolynomial.eval (fun e => padOp d D (piPlus d) e.1 e.2) G) ∧
      (∀ ψ ϕ : Fin D → ℂ, IsUnitVec ψ → IsUnitVec ϕ →
        ((g.eval (-1) : ℝ) : ℂ) = MvPolynomial.eval (fun e => prodProj ψ ϕ e.1 e.2) G) := by
  classical
  obtain ⟨c, hc⟩ := L43.fft_all L G hdeg hinv
  have hq : ∀ (t : ℕ) (p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t)), ∃ q : Polynomial ℝ,
      q.natDegree ≤ 4 * t ∧
      (∀ d : ℕ, 4 ≤ d → ((q.eval (d : ℝ) : ℝ) : ℂ) = jInv p.1.symm p.2.symm (piMinus d)) ∧
      (∀ d : ℕ, 1 ≤ d → ((q.eval (-(d : ℝ)) : ℝ) : ℂ) = jInv p.1.symm p.2.symm (piPlus d)) := by
    intro t p
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      refine ⟨1, by simp, fun d _ => ?_, fun d _ => ?_⟩ <;> simp [jInv]
    · exact QMA2QuantumSep.lemma_4_2 t ht p.1.symm p.2.symm
  choose q hqdeg hqm hqp using hq
  obtain ⟨g, hgdef⟩ : ∃ g : Polynomial ℝ, g = ∑ t ∈ Finset.range (L + 1),
      ∑ p : Equiv.Perm (Fin t) × Equiv.Perm (Fin t), Polynomial.C (c t p).re * q t p := ⟨_, rfl⟩
  have key : ∀ (x : ℝ) (Xv : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      (∑ t ∈ Finset.range (L + 1), ∑ p, c t p * (((q t p).eval x : ℝ) : ℂ)) =
        MvPolynomial.eval (L43.ev Xv) G →
      (MvPolynomial.eval (L43.ev Xv) G).im = 0 →
      ((g.eval x : ℝ) : ℂ) = MvPolynomial.eval (L43.ev Xv) G := by
    intro x Xv h1 h2
    have hre : g.eval x = (MvPolynomial.eval (L43.ev Xv) G).re := by
      rw [← h1, hgdef]
      simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    apply Complex.ext
    · simp [hre]
    · simp [h2]
  have hdegg : g.natDegree ≤ 4 * L := by
    rw [hgdef]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro t ht
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro p _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((hqdeg t p).trans ?_)
    rw [Finset.mem_range] at ht
    omega
  have hval : ∀ X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ,
      MvPolynomial.eval (fun e => X e.1 e.2) G =
        ∑ t ∈ Finset.range (L + 1), ∑ p, c t p * jInv p.1.symm p.2.symm X := fun X => hc X
  have hpadreal : ∀ (d : ℕ) (hdD : d * d ≤ D)
      (Y : Matrix ((Fin d × Fin d) × (Fin d × Fin d)) ((Fin d × Fin d) × (Fin d × Fin d)) ℂ),
      Yᴴ = Y → Y * Y = Y → (∀ i j, (Y i j).im = 0) →
      (MvPolynomial.eval (fun e => padOp d D Y e.1 e.2) G).im = 0 := by
    intro d hdD Y hH hI hR
    apply hreal
    · show (padOp d D Y)ᴴ = padOp d D Y
      rw [L43.padOp_conjTranspose, hH]
    · rw [L43.padOp_mul hdD, hI]
    · exact L43.padOp_real Y hR
  refine ⟨g, hdegg, ?_, ?_, ?_⟩
  · intro d hd hdD
    refine key (d : ℝ) (padOp d D (piMinus d)) ?_ ?_
    · show _ = MvPolynomial.eval (fun e => padOp d D (piMinus d) e.1 e.2) G
      rw [hval]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun p _ => ?_))
      rw [L43.jInv_pad hdD, hqm t p d hd]
    · exact hpadreal d hdD _ L43.piMinus_herm L43.piMinus_idem L43.piMinus_real
  · intro d hd hdD
    refine key (-(d : ℝ)) (padOp d D (piPlus d)) ?_ ?_
    · show _ = MvPolynomial.eval (fun e => padOp d D (piPlus d) e.1 e.2) G
      rw [hval]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun p _ => ?_))
      rw [L43.jInv_pad hdD, hqp t p d hd]
    · exact hpadreal d hdD _ L43.piPlus_herm L43.piPlus_idem L43.piPlus_real
  · intro ψ ϕ hψ hϕ
    have hD : 1 * 1 ≤ D := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · subst h0; simp [IsUnitVec] at hψ
      · omega
    have hq1 : ∀ t p, (((q t p).eval (-1) : ℝ) : ℂ) = 1 := by
      intro t p
      have := hqp t p 1 le_rfl
      rw [Nat.cast_one, L43.jInv_piPlus_one] at this
      exact this
    have hprod : MvPolynomial.eval (fun e => prodProj ψ ϕ e.1 e.2) G =
        ∑ t ∈ Finset.range (L + 1), ∑ p, c t p * (((q t p).eval (-1) : ℝ) : ℂ) := by
      rw [hval]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun p _ => ?_))
      rw [L43.jInv_prod _ _ ψ ϕ hψ hϕ, hq1]
    have hpad1 : MvPolynomial.eval (fun e => padOp 1 D (piPlus 1) e.1 e.2) G =
        ∑ t ∈ Finset.range (L + 1), ∑ p, c t p * (((q t p).eval (-1) : ℝ) : ℂ) := by
      rw [hval]
      refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun p _ => ?_))
      rw [L43.jInv_pad hD, L43.jInv_piPlus_one, hq1]
    refine key (-1) (prodProj ψ ϕ) ?_ ?_
    · exact hprod.symm
    · show (MvPolynomial.eval (fun e => prodProj ψ ϕ e.1 e.2) G).im = 0
      rw [hprod, ← hpad1]
      exact hpadreal 1 hD _ L43.piPlus_herm L43.piPlus_idem L43.piPlus_real
