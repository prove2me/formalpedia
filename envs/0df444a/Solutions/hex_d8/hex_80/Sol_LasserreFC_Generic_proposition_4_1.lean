-- Prove2me | solution 1 for LasserreFC.Generic.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:31:28.757762+00:00
-- url     : https://prove2.me/submissions/21845dcd-4a96-4b09-8e12-6cd54b849074

import Definitions.hex_9e.hex_0d.Def_LasserreFC_Generic_Homog

open scoped BigOperators Matrix
open MvPolynomial

noncomputable section

namespace LasserreFC.Generic

private theorem fullRank_iff_minor_exists {K ι κ : Type*} [Field K] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ K) :
    A.rank = Fintype.card κ ↔ ∃ r : κ → ι, (A.submatrix r id).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨v, hv, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
    have hc : Module.finrank K (Submodule.span K (Set.range A.row)) = Fintype.card κ :=
      (A.rank_eq_finrank_span_row).symm.trans h
    let e := (Fintype.equivFinOfCardEq hc.symm : κ ≃ Fin (Module.finrank K
      (Submodule.span K (Set.range A.row))))
    choose r hr using hv
    refine ⟨r ∘ e, Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_row ?_)⟩
    have he : (A.submatrix (r ∘ e) id).row = v ∘ e := by
      funext i j
      exact congrFun (hr (e i)) j
    rw [he]
    exact hi.comp e e.injective
  · rintro ⟨r, hr⟩
    exact le_antisymm A.rank_le_card_width
      ((Matrix.rank_of_det_ne_zero hr).symm.le.trans (A.rank_submatrix_le r id))

private theorem eval_sum_support_le {n : ℕ} (D : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ D) :
    p.support ⊆ (Finsupp.finite_of_degree_le (σ := Fin n) D).toFinset := by
  intro a ha
  simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply, Finsupp.sum] using (le_totalDegree ha).trans hp

private theorem rename_monomial_as_prod {R : Type*} [CommSemiring R] {n : ℕ}
    (a : Fin n →₀ ℕ) (f : Fin n → Fin (n + 1)) :
    rename f (monomial a (1 : R)) = ∏ i : Fin n, X (f i) ^ a i := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, rename_X]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

private theorem eval_homog_one {n : ℕ} (D : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℂ) : eval (Fin.cons 1 x) (homog D p) = aeval x p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [homog, map_sum, map_mul, map_pow, eval_C, eval_X, Fin.cons_zero,
    one_pow, mul_one, map_prod, Fin.cons_succ, aeval_monomial]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.prod]
  congr 1
  symm
  exact Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
    simp [Finsupp.notMem_support_iff.mp hj]

private theorem hgradx_one {n : ℕ} (D : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℂ) (i : Fin n) : hgradx D p (Fin.cons 1 x) i = cgrad p x i := by
  classical
  have he (q : MvPolynomial (Fin n) ℂ) : eval (Fin.cons 1 x) (rename Fin.succ q) = eval x q := by
    rw [eval_rename]
    rfl
  have hm (a : Fin n →₀ ℕ) :
      eval x (pderiv i (monomial a (1 : ℂ))) * ((p.coeff a : ℝ) : ℂ) =
        aeval x (pderiv i (monomial a (p.coeff a))) := by
    rw [pderiv_monomial, pderiv_monomial]
    simp only [eval_monomial, aeval_monomial, map_mul, map_natCast]
    have hc : algebraMap ℝ ℂ (p.coeff a) = ((p.coeff a : ℝ) : ℂ) := rfl
    rw [hc]
    ring
  unfold hgradx cgrad homog
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, ← rename_monomial_as_prod]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, pderiv_pow,
    pderiv_X_of_ne (Fin.succ_ne_zero i).symm, mul_zero, smul_zero, add_zero,
    pderiv_rename (Fin.succ_injective n)]
  simp only [smul_eq_mul, map_mul, map_pow, eval_X, Fin.cons_zero, one_pow, one_mul, eval_C, he]
  rw [mul_comm, hm]

private theorem sys45_of_sys44 {n k : ℕ} {D0 Dq : ℕ} {D : Fin k → ℕ}
    {p0 q : MvPolynomial (Fin n) ℝ} {p : Fin k → MvPolynomial (Fin n) ℝ}
    (h : Sys44 p0 p q) : Sys45 D0 p0 D p Dq q := by
  obtain ⟨x, hr, hP, hq⟩ := h
  refine ⟨Fin.cons 1 x, fun h => one_ne_zero (congrFun h 0), ?_, ?_, ?_⟩
  · convert hr using 2
    ext i c
    cases c <;> simp [gradMat45, hgradx_one]
  · intro i
    simpa only [eval_homog_one] using hP i
  · simpa only [eval_homog_one] using hq


private abbrev Param (n k : ℕ) (d : Fin (k + 2) → ℕ) :=
  Σ c : Fin (k + 2), {a : Fin n →₀ ℕ // a.degree ≤ d c}

private local instance boundedMonomialsFintype {n D : ℕ} :
    Fintype {a : Fin n →₀ ℕ // a.degree ≤ D} :=
  (Finsupp.finite_of_degree_le (σ := Fin n) D).fintype

private local instance finiteParam {n k : ℕ} {d : Fin (k + 2) → ℕ} : Fintype (Param n k d) :=
  inferInstanceAs (Fintype (Σ c : Fin (k + 2), {a : Fin n →₀ ℕ // a.degree ≤ d c}))

private def paramInclusion {n k : ℕ} {d : Fin (k + 2) → ℕ} :
    Param n k d → Fin (k + 2) × (Fin n →₀ ℕ) := fun a => (a.1, a.2.1)

private def universalHomog {n k : ℕ} (d : Fin (k + 2) → ℕ) (c : Fin (k + 2)) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial (Param n k d) ℝ) :=
  ∑ a : {a : Fin n →₀ ℕ // a.degree ≤ d c},
    C (X ⟨c, a⟩) * X 0 ^ (d c - a.1.degree) * ∏ i : Fin n, X i.succ ^ a.1 i

private theorem universalHomog_homogeneous {n k : ℕ} (d : Fin (k + 2) → ℕ)
    (c : Fin (k + 2)) : (universalHomog (n := n) d c).IsHomogeneous (d c) := by
  classical
  unfold universalHomog
  apply IsHomogeneous.sum
  intro a _
  have h := ((isHomogeneous_X_pow (R := MvPolynomial (Param n k d) ℝ) (0 : Fin (n + 1))
      (d c - a.1.degree)).C_mul (X ⟨c, a⟩)).mul
    (IsHomogeneous.prod Finset.univ (fun i : Fin n => X i.succ ^ a.1 i) (fun i => a.1 i)
      (fun i _ => isHomogeneous_X_pow _ _))
  simpa only [← Finsupp.degree_eq_sum, Nat.sub_add_cancel a.2] using h

private def specialize {n k : ℕ} {d : Fin (k + 2) → ℕ}
    (P : Fin (k + 2) → MvPolynomial (Fin n) ℝ) : MvPolynomial (Param n k d) ℝ →+* ℂ :=
  Complex.ofRealHom.comp (eval (tupleCoeffs P ∘ paramInclusion))

private theorem universalHomog_specialize {n k : ℕ} (d : Fin (k + 2) → ℕ)
    (P : Fin (k + 2) → MvPolynomial (Fin n) ℝ) (c : Fin (k + 2))
    (hP : (P c).totalDegree ≤ d c) :
    map (specialize P) (universalHomog d c) = homog (d c) (P c) := by
  classical
  unfold universalHomog homog
  simp only [map_sum, map_mul, map_pow, map_C, map_X, map_prod, specialize, RingHom.comp_apply,
    eval_X, Function.comp_apply, tupleCoeffs, paramInclusion, Complex.ofRealHom_eq_coe]
  let S := (Finsupp.finite_of_degree_le (σ := Fin n) (d c)).toFinset
  have hS (a : Fin n →₀ ℕ) : a ∈ S ↔ a.degree ≤ d c := by
    simp [S]
  let f (a : Fin n →₀ ℕ) : MvPolynomial (Fin (n + 1)) ℂ :=
    C (Complex.ofReal ((P c).coeff a)) * X 0 ^ (d c - a.degree) * ∏ i : Fin n, X i.succ ^ a i
  change (∑ a : {a : Fin n →₀ ℕ // a.degree ≤ d c}, f a.1) = ∑ a ∈ (P c).support, f a
  have hsum : (∑ a : {a : Fin n →₀ ℕ // a.degree ≤ d c}, f a.1) = ∑ a ∈ S, f a := by
    refine Finset.sum_bij (fun a _ => a.1) (fun a _ => (hS a.1).mpr a.2) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro a ha
      exact ⟨⟨a, (hS a).mp ha⟩, Finset.mem_univ _, rfl⟩
  rw [hsum]
  symm
  apply Finset.sum_subset (eval_sum_support_le _ _ hP)
  intro a _ ha
  simp [f, notMem_support_iff.mp ha]

private def gradColumn {k : ℕ} : Option (Fin k) → Fin (k + 2) :=
  fun c => c.elim 0 (fun i => i.succ.castSucc)

private def universalGrad {n k : ℕ} (d : Fin (k + 2) → ℕ) :
    Matrix (Fin n) (Option (Fin k)) (MvPolynomial (Fin (n + 1)) (MvPolynomial (Param n k d) ℝ)) :=
  Matrix.of fun i c => pderiv i.succ (universalHomog d (gradColumn c))

private theorem universalMinor_homogeneous {n k : ℕ} (d : Fin (k + 2) → ℕ)
    (r : Option (Fin k) → Fin n) :
    ((universalGrad d).submatrix r id).det.IsHomogeneous (∑ c, (d (gradColumn c) - 1)) := by
  classical
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  rw [← map_intCast (C : MvPolynomial (Param n k d) ℝ →+* _)]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.prod
  intro c _
  exact (universalHomog_homogeneous d (gradColumn c)).pderiv


private abbrev DegreeMonomials (σ : Type*) (m : ℕ) := {a : σ →₀ ℕ // a.degree = m}

private local instance degreeMonomialsFintype {σ : Type*} [Finite σ] (m : ℕ) :
    Fintype (DegreeMonomials σ m) := (Finsupp.finite_of_degree_eq (σ := σ) m).fintype

private theorem homogeneous_sum_monomials {K σ : Type*} [CommRing K] [Finite σ] {m : ℕ}
    (p : MvPolynomial σ K) (hp : p.IsHomogeneous m) :
    (∑ a : DegreeMonomials σ m, monomial a.1 (p.coeff a.1)) = p := by
  classical
  ext a
  simp only [coeff_sum, coeff_monomial]
  by_cases ha : a.degree = m
  · rw [Finset.sum_eq_single (⟨a, ha⟩ : DegreeMonomials σ m)]
    · simp
    · intro j _ hj
      simp [show ↑j ≠ a from fun h => hj (Subtype.ext h)]
    · simp
  · have hzero : p.coeff a = 0 := hp.coeff_eq_zero ha
    rw [hzero]
    exact Finset.sum_eq_zero fun j _ => if_neg (show j.1 ≠ a from fun h => ha (h ▸ j.2))

private theorem homogeneousComponent_mul_of_homogeneous {K σ : Type*} [CommRing K]
    {f : MvPolynomial σ K} {e : ℕ} (hf : f.IsHomogeneous e) (p : MvPolynomial σ K)
    {m : ℕ} (he : e ≤ m) :
    homogeneousComponent m (p * f) = homogeneousComponent (m - e) p * f := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl),
      homogeneousComponent_of_mem ((isHomogeneous_monomial c rfl).mul hf)]
    by_cases h : a.degree = m - e
    · simp [h, Nat.sub_add_cancel he]
    · have hne : a.degree + e ≠ m := by omega
      simp [Ne.symm h, Ne.symm hne]
  | add p q hp hq => simp [add_mul, hp, hq]

private theorem highDegree_monomial_mem {σ : Type*} [Fintype σ]
    {I : Ideal (MvPolynomial σ ℂ)} (hI : ∀ (x : σ → ℂ), x ∈ zeroLocus ℂ I → x = 0)
    (m₀ : ℕ) : ∃ m : ℕ, m₀ ≤ m ∧ ∀ a : DegreeMonomials σ m, monomial a.1 1 ∈ I := by
  classical
  have hr (i : σ) : (X i : MvPolynomial σ ℂ) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I]
    intro x hx
    simp [hI x hx]
  choose e he using fun i => Ideal.mem_radical_iff.mp (hr i)
  let B := ∑ i, e i
  refine ⟨B + m₀ + 1, by omega, fun a => ?_⟩
  have hi : ∃ i, e i ≤ a.1 i := by
    by_contra! h
    have hs : (∑ i, a.1 i) ≤ B := Finset.sum_le_sum fun i _ => (h i).le
    rw [← Finsupp.degree_eq_sum, a.2] at hs
    omega
  obtain ⟨i, hi⟩ := hi
  have hs : Finsupp.single i (e i) ≤ a.1 := Finsupp.single_le_iff.mpr hi
  have hfactor : monomial a.1 (1 : ℂ) =
      monomial (a.1 - Finsupp.single i (e i)) 1 * X i ^ e i := by
    rw [X_pow_eq_monomial, monomial_mul, mul_one, tsub_add_cancel_of_le hs]
  rw [hfactor]
  exact I.mul_mem_left _ (he i)

private theorem finiteEquations {B : Type*} [CommRing B] [IsNoetherianRing B]
    (S : Set B) : ∃ T : Finset B, ↑T ⊆ S ∧ Ideal.span (↑T : Set B) = Ideal.span S := by
  classical
  obtain ⟨U, hU⟩ := IsNoetherian.noetherian (Ideal.span S : Submodule B B)
  have hsub : (↑U : Set B) ⊆ Submodule.span B S := by
    change (↑U : Set B) ⊆ (Ideal.span S : Ideal B)
    rw [← hU]
    exact Submodule.subset_span
  obtain ⟨T, hTS, hUT⟩ := Submodule.subset_span_finite_of_subset_span hsub
  refine ⟨T, hTS, le_antisymm (Ideal.span_mono hTS) ?_⟩
  change (Ideal.span S : Submodule B B) ≤ Submodule.span B (↑T : Set B)
  rw [← hU]
  exact Submodule.span_le.mpr hUT


private abbrev Columns (σ ι : Type*) (e : ι → ℕ) (m : ℕ) :=
  Σ i : ι, DegreeMonomials σ (m - e i)

private def coefficientMatrix {B σ ι : Type*} [CommRing B] (f : ι → MvPolynomial σ B)
    (e : ι → ℕ) (m : ℕ) : Matrix (DegreeMonomials σ m) (Columns σ ι e m) B :=
  Matrix.of fun a j => coeff a.1 (monomial j.2.1 1 * f j.1)

private theorem coefficientMatrix_surjective_of_no_root {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : ι → MvPolynomial σ ℂ} {e : ι → ℕ} (hf : ∀ i, (f i).IsHomogeneous (e i))
    (h : ¬ ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (f i) = 0) (m₀ : ℕ) :
    ∃ m, m₀ ≤ m ∧ (∀ i, e i ≤ m) ∧ Function.Surjective (coefficientMatrix f e m).mulVecLin := by
  classical
  let I := Ideal.span (Set.range f)
  have hI : ∀ x, x ∈ zeroLocus ℂ I → x = 0 := by
    intro x hx
    by_contra hx0
    refine h ⟨x, hx0, fun i => ?_⟩
    have hi := (mem_zeroLocus_iff.mp hx) (f i) Ideal.mem_span_range_self
    exact hi
  obtain ⟨m, hm, hmon⟩ := highDegree_monomial_mem hI (max m₀ (Finset.univ.sup e))
  have he (i : ι) : e i ≤ m :=
    (Finset.le_sup (f := e) (Finset.mem_univ i)).trans ((le_max_right _ _).trans hm)
  refine ⟨m, (le_max_left _ _).trans hm, he, fun y => ?_⟩
  let p : MvPolynomial σ ℂ := ∑ a : DegreeMonomials σ m, monomial a.1 (y a)
  have hp : p.IsHomogeneous m := by
    exact IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_monomial _ a.2
  have hpI : p ∈ I := by
    apply Ideal.sum_mem
    intro a _
    simpa only [C_mul_monomial, mul_one] using I.mul_mem_left (C (y a)) (hmon a)
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hpI
  have hcombine : ∑ i, homogeneousComponent (m - e i) (g i) * f i = p := by
    have hc := congrArg (homogeneousComponent m) hg
    simpa only [map_sum, homogeneousComponent_mul_of_homogeneous (hf _) _ (he _),
      homogeneousComponent_eq_self hp] using hc
  let u (i : ι) := homogeneousComponent (m - e i) (g i)
  have heq : (∑ j : Columns σ ι e m,
      C (coeff j.2.1 (u j.1)) * (monomial j.2.1 1 * f j.1)) = p := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i, u i * f i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [← mul_assoc, C_mul_monomial, mul_one, ← Finset.sum_mul]
        rw [homogeneous_sum_monomials _ (homogeneousComponent_isHomogeneous _ _)]
      _ = p := hcombine
  refine ⟨fun j => coeff j.2.1 (u j.1), funext fun a => ?_⟩
  have hc := congrArg (coeff a.1) heq
  simp only [coeff_sum, coeff_C_mul] at hc
  rw [show coeff a.1 p = y a by
    classical
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [show ↑b ≠ a.1 from fun h => hb (Subtype.ext h)]
    · simp] at hc
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, coefficientMatrix, mul_comm] using hc

private theorem no_root_of_coefficientMatrix_surjective {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : ι → MvPolynomial σ ℂ} {e : ι → ℕ} {m : ℕ} (he : ∀ i, e i ≤ m)
    (hf : ∀ i, (f i).IsHomogeneous (e i)) (hs : Function.Surjective (coefficientMatrix f e m).mulVecLin) :
    ¬ ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  classical
  rintro ⟨x, hx, hzero⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hp : (X i ^ m : MvPolynomial σ ℂ).IsHomogeneous m := isHomogeneous_X_pow _ _
  obtain ⟨v, hv⟩ := hs (fun a => coeff a.1 (X i ^ m))
  let q : MvPolynomial σ ℂ := ∑ j : Columns σ ι e m, C (v j) * (monomial j.2.1 1 * f j.1)
  have hq : q.IsHomogeneous m := by
    apply IsHomogeneous.sum
    intro j _
    simpa only [Nat.sub_add_cancel (he j.1)] using
      ((isHomogeneous_monomial (d := j.2.1) (1 : ℂ) j.2.2).mul (hf j.1)).C_mul (v j)
  have heq : q = X i ^ m := by
    ext a
    by_cases ha : a.degree = m
    · have hc := congrFun hv (⟨a, ha⟩ : DegreeMonomials σ m)
      simpa [q, coeff_sum, coeff_C_mul, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, coefficientMatrix, mul_comm] using hc
    · have hz (r : MvPolynomial σ ℂ) (hr : r.IsHomogeneous m) : coeff a r = 0 :=
        hr.coeff_eq_zero ha
      rw [hz q hq, hz _ hp]
  have hxzero : eval x q = 0 := by simp [q, hzero]
  rw [heq, map_pow, eval_X] at hxzero
  exact pow_ne_zero _ hi hxzero


private theorem coefficientMatrix_map {B K σ ι : Type*} [CommRing B] [CommRing K]
    (ψ : B →+* K) (f : ι → MvPolynomial σ B) (e : ι → ℕ) (m : ℕ) :
    (coefficientMatrix f e m).map ψ = coefficientMatrix (fun i => map ψ (f i)) e m := by
  ext a j
  change ψ (coeff a.1 (monomial j.2.1 1 * f j.1)) =
    coeff a.1 (monomial j.2.1 1 * map ψ (f j.1))
  rw [← coeff_map ψ, map_mul, map_monomial, map_one]

private theorem surjective_mulVecLin_iff_minor_exists {K ι κ : Type*} [Field K]
    [Fintype ι] [Fintype κ] [DecidableEq ι] (A : Matrix ι κ K) :
    Function.Surjective A.mulVecLin ↔ ∃ r : ι → κ, (Aᵀ.submatrix r id).det ≠ 0 := by
  classical
  rw [← fullRank_iff_minor_exists, Matrix.rank_transpose, Matrix.rank,
    ← Module.finrank_fintype_fun_eq_card K, ← LinearMap.range_eq_top]
  exact ⟨fun h => by rw [h, finrank_top], Submodule.eq_top_of_finrank_eq⟩

private theorem projectiveElimination {τ σ ι : Type*} [Fintype τ] [Fintype σ] [Fintype ι]
    (f : ι → MvPolynomial σ (MvPolynomial τ ℝ)) (e : ι → ℕ)
    (hf : ∀ i, (f i).IsHomogeneous (e i)) :
    ∃ R : MvPolynomial τ ℝ, ∀ b : τ → ℝ, eval b R = 0 ↔
      ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (Complex.ofRealHom.comp (eval b)) (f i)) = 0 := by
  classical
  let S : Set (MvPolynomial τ ℝ) := {p | ∃ (m : ℕ) (_ : ∀ i, e i ≤ m)
    (r : DegreeMonomials σ m → Columns σ ι e m),
      p = ((coefficientMatrix f e m)ᵀ.submatrix r id).det}
  obtain ⟨T, hTS, hT⟩ := finiteEquations S
  refine ⟨∑ p ∈ T, p ^ 2, fun b => ?_⟩
  have htest : (∀ p ∈ S, eval b p = 0) ↔
      ∃ x : σ → ℂ, x ≠ 0 ∧ ∀ i, eval x (map (Complex.ofRealHom.comp (eval b)) (f i)) = 0 := by
    let ψ := Complex.ofRealHom.comp (eval b)
    let g (i : ι) := map ψ (f i)
    have hg (i : ι) : (g i).IsHomogeneous (e i) := (hf i).map ψ
    have hdet (m : ℕ) (r : DegreeMonomials σ m → Columns σ ι e m) :
        ψ (((coefficientMatrix f e m)ᵀ.submatrix r id).det) =
          ((coefficientMatrix g e m)ᵀ.submatrix r id).det := by
      rw [RingHom.map_det]
      congr 1
      exact congrArg (fun M : Matrix (DegreeMonomials σ m) (Columns σ ι e m) ℂ =>
        Mᵀ.submatrix r id) (coefficientMatrix_map ψ f e m)
    constructor
    · intro hz
      by_contra hroot
      obtain ⟨m, _, he, hm⟩ := coefficientMatrix_surjective_of_no_root hg hroot 0
      obtain ⟨r, hr⟩ := (surjective_mulVecLin_iff_minor_exists _).mp hm
      apply hr
      rw [← hdet]
      change Complex.ofRealHom (eval b _) = 0
      rw [hz _ ⟨m, he, r, rfl⟩, map_zero]
    · rintro ⟨x, hx, hzero⟩ p ⟨m, he, r, rfl⟩
      by_contra hp
      have hp' : ψ (((coefficientMatrix f e m)ᵀ.submatrix r id).det) ≠ 0 := by
        exact fun h => hp (Complex.ofReal_injective (h.trans Complex.ofReal_zero.symm))
      rw [hdet] at hp'
      have hs := (surjective_mulVecLin_iff_minor_exists _).mpr ⟨r, hp'⟩
      exact no_root_of_coefficientMatrix_surjective he hg hs ⟨x, hx, hzero⟩
  rw [← htest, map_sum]
  simp only [map_pow, Finset.sum_eq_zero_iff_of_nonneg (fun p _ => sq_nonneg (eval b p)),
    sq_eq_zero_iff]
  refine ⟨fun hz p hp => ?_, fun hz p hp => hz p (hTS hp)⟩
  have hker : Ideal.span (↑T : Set (MvPolynomial τ ℝ)) ≤ RingHom.ker (eval b) :=
    Ideal.span_le.mpr hz
  rw [hT] at hker
  exact hker (Ideal.subset_span hp)

private abbrev EquationIndex (n k : ℕ) := (Option (Fin k) → Fin n) ⊕ Option (Fin k)

private def universalEquations {n k : ℕ} (d : Fin (k + 2) → ℕ) :
    EquationIndex n k → MvPolynomial (Fin (n + 1)) (MvPolynomial (Param n k d) ℝ)
  | .inl r => ((universalGrad d).submatrix r id).det
  | .inr none => universalHomog d (Fin.last (k + 1))
  | .inr (some i) => universalHomog d i.succ.castSucc

private def equationDegrees {n k : ℕ} (d : Fin (k + 2) → ℕ) : EquationIndex n k → ℕ
  | .inl _ => ∑ c, (d (gradColumn c) - 1)
  | .inr none => d (Fin.last (k + 1))
  | .inr (some i) => d i.succ.castSucc

private theorem universalEquations_homogeneous {n k : ℕ} (d : Fin (k + 2) → ℕ)
    (j : EquationIndex n k) : (universalEquations d j).IsHomogeneous (equationDegrees d j) := by
  rcases j with r | (_ | i)
  · exact universalMinor_homogeneous d r
  · exact universalHomog_homogeneous d _
  · exact universalHomog_homogeneous d _

private theorem universalGrad_evaluate {n k : ℕ} (d : Fin (k + 2) → ℕ)
    (P : Fin (k + 2) → MvPolynomial (Fin n) ℝ) (hP : ∀ c, (P c).totalDegree ≤ d c)
    (x : Fin (n + 1) → ℂ) :
    (universalGrad d).map ((eval x).comp (map (specialize P))) =
      gradMat45 (d 0) (P 0) (fun i : Fin k => d i.succ.castSucc)
        (fun i : Fin k => P i.succ.castSucc) x := by
  ext i c
  change eval x (map (specialize P) (pderiv i.succ (universalHomog d (gradColumn c)))) = _
  rw [← pderiv_map, universalHomog_specialize d P _ (hP _)]
  cases c <;> rfl

private theorem equations_iff_sys45 {n k : ℕ} (d : Fin (k + 2) → ℕ)
    (P : Fin (k + 2) → MvPolynomial (Fin n) ℝ) (hP : ∀ c, (P c).totalDegree ≤ d c) :
    (∃ x : Fin (n + 1) → ℂ, x ≠ 0 ∧
      ∀ j, eval x (map (specialize P) (universalEquations d j)) = 0) ↔
      Sys45 (d 0) (P 0) (fun i : Fin k => d i.succ.castSucc)
        (fun i : Fin k => P i.succ.castSucc) (d (Fin.last (k + 1))) (P (Fin.last (k + 1))) := by
  classical
  unfold Sys45
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  let A := gradMat45 (d 0) (P 0) (fun i : Fin k => d i.succ.castSucc)
    (fun i : Fin k => P i.succ.castSucc) x
  have hminor (r : Option (Fin k) → Fin n) :
      eval x (map (specialize P) (universalEquations d (.inl r))) = (A.submatrix r id).det := by
    change ((eval x).comp (map (specialize P))) (((universalGrad d).submatrix r id).det) = _
    rw [RingHom.map_det]
    exact congrArg (fun M : Matrix (Fin n) (Option (Fin k)) ℂ => (M.submatrix r id).det)
      (universalGrad_evaluate d P hP x)
  have hnone : eval x (map (specialize P) (universalEquations d (.inr none))) =
      eval x (homog (d (Fin.last (k + 1))) (P (Fin.last (k + 1)))) :=
    congrArg (eval x) (universalHomog_specialize d P _ (hP _))
  have hsome (i : Fin k) : eval x (map (specialize P) (universalEquations d (.inr (some i)))) =
      eval x (homog (d i.succ.castSucc) (P i.succ.castSucc)) :=
    congrArg (eval x) (universalHomog_specialize d P _ (hP _))
  have hr : A.rank ≤ Fintype.card (Fin k) ↔ ∀ r : Option (Fin k) → Fin n,
      (A.submatrix r id).det = 0 := by
    have heq : (∀ r : Option (Fin k) → Fin n, (A.submatrix r id).det = 0) ↔
        ¬ ∃ r : Option (Fin k) → Fin n, (A.submatrix r id).det ≠ 0 := by simp
    rw [heq, ← fullRank_iff_minor_exists]
    have hle := A.rank_le_card_width
    simp only [Fintype.card_option] at hle ⊢
    omega
  constructor
  · intro h
    exact ⟨hr.mpr fun r => (hminor r).symm.trans (h (.inl r)),
      fun i => (hsome i).symm.trans (h (.inr (some i))), (hnone.symm.trans (h (.inr none)))⟩
  · rintro ⟨h, hp, hq⟩ (r | (_ | i))
    · exact (hminor r).trans (hr.mp h r)
    · exact hnone.trans hq
    · exact (hsome i).trans (hp i)

end LasserreFC.Generic

open LasserreFC.Generic

theorem solution {n k : ℕ} (_hk : k ≤ n) (d : Fin (k + 2) → ℕ) :
    ∃ R : MvPolynomial (Fin (k + 2) × (Fin n →₀ ℕ)) ℝ,
      ∀ P : Fin (k + 2) → MvPolynomial (Fin n) ℝ, (∀ i, (P i).totalDegree ≤ d i) →
        ((MvPolynomial.eval (tupleCoeffs P) R = 0 ↔
            Sys45 (d 0) (P 0) (fun i : Fin k => d i.succ.castSucc)
              (fun i : Fin k => P i.succ.castSucc) (d (Fin.last (k + 1))) (P (Fin.last (k + 1)))) ∧
          (MvPolynomial.eval (tupleCoeffs P) R ≠ 0 →
            ¬ Sys44 (P 0) (fun i : Fin k => P i.succ.castSucc) (P (Fin.last (k + 1))))) := by
  classical
  let : Fintype (Param n k d) := finiteParam
  obtain ⟨R, hR⟩ := projectiveElimination (universalEquations (n := n) d) (equationDegrees d)
    (universalEquations_homogeneous d)
  refine ⟨rename paramInclusion R, fun P hP => ?_⟩
  have hiff : eval (tupleCoeffs P) (rename paramInclusion R) = 0 ↔
      Sys45 (d 0) (P 0) (fun i : Fin k => d i.succ.castSucc)
        (fun i : Fin k => P i.succ.castSucc) (d (Fin.last (k + 1))) (P (Fin.last (k + 1))) := by
    rw [eval_rename]
    exact (hR (tupleCoeffs P ∘ paramInclusion)).trans (equations_iff_sys45 d P hP)
  exact ⟨hiff, fun hne ha => hne (hiff.mpr (sys45_of_sys44 ha))⟩
