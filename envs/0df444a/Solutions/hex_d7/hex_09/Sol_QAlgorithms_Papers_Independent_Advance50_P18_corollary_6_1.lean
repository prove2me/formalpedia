-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P18.corollary_6_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:50:37.81894+00:00
-- url     : https://prove2.me/submissions/68977f7d-1f8c-41ba-b01e-566675c94bb0

import Definitions.hex_f4.hex_10.Def_QAlgorithms_Papers_Independent_Advance50_P18

open Real
open scoped ComplexConjugate

lemma jensen_sub {κ : Type*} [Fintype κ] (t x : κ → ℝ) (ht : ∀ j, 0 ≤ t j)
    (hs : ∑ j, t j ≤ 1) (hx : ∀ j, 0 ≤ x j) :
    ∑ j, t j * negMulLog (x j) ≤ negMulLog (∑ j, t j * x j) := by
  set s := ∑ j, t j with hsdef
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun j _ => ht j) : 0 ≤ s) with h0 | hpos
  · have : ∀ j, t j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ht j)).mp h0.symm j (Finset.mem_univ _)
      exact this
    simp [this]
  · have hc := concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => t j / s)
      (p := x) (fun j _ => div_nonneg (ht j) hpos.le)
      (by rw [← Finset.sum_div, div_self hpos.ne'])
      (fun j _ => Set.mem_Ici.mpr (hx j))
    simp only [smul_eq_mul] at hc
    have hs0 : s ≠ 0 := ne_of_gt hpos
    set y := ∑ j, t j * x j
    have hy : ∑ j, t j / s * x j = y * s⁻¹ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hy, negMulLog_mul] at hc
    have hl : ∑ j, t j * negMulLog (x j) = s * ∑ j, t j / s * negMulLog (x j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by field_simp
    rw [hl]
    have h1 : s * (s⁻¹ * negMulLog y + y * negMulLog s⁻¹) = negMulLog y + y * Real.log s := by
      simp only [negMulLog, Real.log_inv]
      field_simp
    have hy0 : 0 ≤ y := Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (hx j)
    have hlog : Real.log s ≤ 0 := Real.log_nonpos hpos.le hs
    nlinarith [mul_le_mul_of_nonneg_left hc hpos.le, mul_nonpos_of_nonneg_of_nonpos hy0 hlog]

lemma stoch_ineq {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) (x : κ → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hrow : ∀ i, ∑ j, T i j ≤ 1) (hx : ∀ j, 0 ≤ x j)
    (hcol : ∀ j, x j ≠ 0 → ∑ i, T i j = 1) :
    ∑ j, negMulLog (x j) ≤ ∑ i, negMulLog (∑ j, T i j * x j) := by
  calc ∑ j, negMulLog (x j) = ∑ i, ∑ j, T i j * negMulLog (x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        by_cases h : x j = 0
        · simp [h]
        · rw [hcol j h, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => jensen_sub _ _ (hT i) (hrow i) hx

lemma lam_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (c : ι → κ → ℂ) (lam : ι → ℝ)
    (horth : ∀ i l, ∑ j, c i j * conj (c l j) = if i = l then (lam i : ℂ) else 0) (i : ι) :
    lam i = ∑ j, ‖c i j‖ ^ 2 := by
  have h := horth i i
  simp only [if_true, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h.symm

lemma bessel_row {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (c : ι → κ → ℂ) (lam : ι → ℝ)
    (horth : ∀ i l, ∑ j, c i j * conj (c l j) = if i = l then (lam i : ℂ) else 0) (k : κ) :
    ∑ i, ‖c i k‖ ^ 2 / lam i ≤ 1 := by
  set s := ∑ i, ‖c i k‖ ^ 2 / lam i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
    (by rw [lam_nonneg c lam horth i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set v : κ → ℂ := fun k' => ∑ i, conj (c i k) * c i k' / (lam i : ℂ) with hv
  have hvk : v k = (s : ℂ) := by
    simp only [hv, hs]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hzero : ∀ i, lam i = 0 → ∀ j, c i j = 0 := by
    intro i hi j
    have := lam_nonneg c lam horth i
    rw [hi] at this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖c i j‖)).mp this.symm j
      (Finset.mem_univ _)
    simpa using h2
  have hsum : ∑ k', v k' * conj (v k') = (s : ℂ) := by
    simp only [hv, map_sum, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hs]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have : ∀ y, ∑ x, conj (c y k) * c y x / (lam y : ℂ) * (c i k * conj (c i x) / (lam i : ℂ))
        = conj (c y k) * c i k / ((lam y : ℂ) * lam i) * ∑ x, c y x * conj (c i x) := by
      intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => by ring
    simp only [this, horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    by_cases h : lam i = 0
    · simp [h]
    · have : (lam i : ℂ) ≠ 0 := by exact_mod_cast h
      push_cast
      field_simp
  have hle : ‖v k‖ ^ 2 ≤ ∑ k', ‖v k'‖ ^ 2 :=
    Finset.single_le_sum (f := fun k' => ‖v k'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hsum' : ∑ k', ‖v k'‖ ^ 2 = s := by
    have : ((∑ k', ‖v k'‖ ^ 2 : ℝ) : ℂ) = (s : ℂ) := by
      rw [← hsum]; push_cast
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    exact_mod_cast this
  rw [hvk, hsum', Complex.norm_real, Real.norm_eq_abs, sq_abs] at hle
  nlinarith

lemma upper_entropy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (c : ι → κ → ℂ)
    (lam : ι → ℝ) (w : κ → ℝ)
    (horth : ∀ i l, ∑ j, c i j * conj (c l j) = if i = l then (lam i : ℂ) else 0)
    (hcol : ∀ j, ∑ i, ‖c i j‖ ^ 2 = w j) :
    ∑ i, negMulLog (lam i) ≤ ∑ j, negMulLog (w j) := by
  have hl0 : ∀ i, 0 ≤ lam i := fun i => by
    rw [lam_nonneg c lam horth i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero : ∀ i, lam i = 0 → ∀ j, c i j = 0 := by
    intro i hi j
    have := lam_nonneg c lam horth i
    rw [hi] at this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖c i j‖)).mp this.symm j
      (Finset.mem_univ _)
    simpa using h2
  have key := stoch_ineq (fun j i => ‖c i j‖ ^ 2 / lam i) lam
    (fun j i => div_nonneg (sq_nonneg _) (hl0 i)) (fun j => bessel_row c lam horth j) hl0
    (by
      intro i hi
      rw [← Finset.sum_div, ← lam_nonneg c lam horth i, div_self hi])
  convert key using 2 with j _
  congr 1
  rw [← hcol j]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : lam i = 0
  · simp [h, hzero i h j]
  · field_simp

lemma lower_entropy {K ι J : Type*} [Fintype K] [Fintype ι] [Fintype J]
    (T : K → ι → J → ℝ) (p : K → ℝ) (ν : J → ℝ) (lam : ι → ℝ)
    (hT : ∀ k i j, 0 ≤ T k i j) (hrow : ∀ k i, ∑ j, T k i j = 1) (hcol : ∀ k j, ∑ i, T k i j = 1)
    (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (hν : ∀ j, 0 ≤ ν j)
    (hlam : ∀ i, lam i = ∑ k, p k * ∑ j, T k i j * ν j) :
    ∑ j, negMulLog (ν j) ≤ ∑ i, negMulLog (lam i) := by
  calc ∑ j, negMulLog (ν j) = ∑ k, p k * ∑ j, negMulLog (ν j) := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ k, p k * ∑ i, negMulLog (∑ j, T k i j * ν j) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
        exact stoch_ineq (T k) ν (hT k) (fun i => (hrow k i).le) hν (fun j _ => hcol k j)
    _ = ∑ i, ∑ k, p k * negMulLog (∑ j, T k i j * ν j) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ i, negMulLog (lam i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hlam i]
        exact jensen_sub p _ hp hp1.le (fun k => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hT k i j) (hν j))

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P18

lemma normsq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl

lemma col_norm {J : Type*} [Fintype J] [DecidableEq J] (U : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (j : J) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have : ((∑ i, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← normsq_cast]; push_cast; ring
  exact_mod_cast this

lemma row_norm {J : Type*} [Fintype J] [DecidableEq J] (U : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (i : J) : ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have : ((∑ j, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := normsq_cast (U i j); rw [mul_comm]; exact_mod_cast this
  exact_mod_cast this

lemma conj_diag_apply {J : Type*} [Fintype J] [DecidableEq J] (C : Matrix J J ℂ) (d : J → ℝ)
    (i l : J) :
    (C * Matrix.diagonal (fun j => (d j : ℂ)) * C.conjTranspose) i l
      = ∑ j, C i j * (d j : ℂ) * conj (C l j) := by
  rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

lemma kron_decomp {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (anc : Matrix A A ℂ) (hA : anc.IsHermitian) (x : X) :
    Matrix.kronecker (pureDensity (ket x)) anc =
      Matrix.kronecker (1 : Matrix X X ℂ) (hA.eigenvectorUnitary : Matrix A A ℂ) *
      Matrix.diagonal (fun j : X × A => (((if j.1 = x then hA.eigenvalues j.2 else 0 : ℝ)) : ℂ)) *
      (Matrix.kronecker (1 : Matrix X X ℂ) (hA.eigenvectorUnitary : Matrix A A ℂ)).conjTranspose := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hP : pureDensity (ket x) = (1 : Matrix X X ℂ) * pureDensity (ket x) * 1 := by simp
  rw [hP, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  congr 2
  ext ⟨y, b⟩ ⟨y', b'⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, pureDensity, ket,
    Matrix.of_apply, mul_one, one_mul, Function.comp_apply, Prod.mk.injEq]
  by_cases h1 : y = x <;> by_cases h2 : y' = x <;> by_cases h3 : b = b' <;>
    simp [h1, h2, h3, EuclideanSpace.single_apply]
  · subst h1; intro h; exact absurd h.symm h2

lemma kron_unitary {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (W : Matrix A A ℂ) (hW : W ∈ Matrix.unitaryGroup A ℂ) :
    Matrix.kronecker (1 : Matrix X X ℂ) W ∈ Matrix.unitaryGroup (X × A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hW' := Matrix.mem_unitaryGroup_iff'.mp hW
  simp only [Matrix.kronecker, Matrix.star_eq_conjTranspose] at hW' ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    one_mul, hW', Matrix.one_kronecker_one]

lemma negMulLog_sum_split {K J : Type*} [Fintype K] [Fintype J] (p : K → ℝ) (d : J → ℝ)
    (hp1 : ∑ k, p k = 1) (hd1 : ∑ j, d j = 1) :
    ∑ kj : K × J, negMulLog (p kj.1 * d kj.2) = ∑ k, negMulLog (p k) + ∑ j, negMulLog (d j) := by
  rw [Fintype.sum_prod_type]
  simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd1, hp1,
    mul_one, one_mul]

open scoped ComplexOrder in
theorem core {K X A : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype A] [DecidableEq A]
    (E : KeyedUnitaryEnsemble K (X × A)) (anc : Matrix A A ℂ) (rho0 : Matrix (X × A) (X × A) ℂ)
    (h : PQC (classicalSource X) E anc rho0) :
    Real.log (Fintype.card X) ≤ ∑ k, negMulLog (E.p k) := by
  obtain ⟨⟨hp0, hp1, hU⟩, hanc, hrho, hS⟩ := h
  have hx : ∀ x : X, encrypt E (Matrix.kronecker (pureDensity (ket x)) anc) = rho0 :=
    fun x => (hS _ ⟨x, rfl⟩).2
  have hA : anc.IsHermitian := hanc.1.isHermitian
  set μ := hA.eigenvalues with hμdef
  have hμ0 : ∀ a, 0 ≤ μ a := hanc.1.eigenvalues_nonneg
  have hμ1 : ∑ a, μ a = 1 := by
    have := hA.trace_eq_sum_eigenvalues
    rw [hanc.2] at this
    simpa [hμdef] using (congrArg Complex.re this).symm
  have hR : rho0.IsHermitian := hrho.1.isHermitian
  set lam := hR.eigenvalues with hlamdef
  set Q : Matrix (X × A) (X × A) ℂ := (hR.eigenvectorUnitary : Matrix (X × A) (X × A) ℂ) with hQ
  set V := Matrix.kronecker (1 : Matrix X X ℂ) (hA.eigenvectorUnitary : Matrix A A ℂ) with hV
  have hVu : V ∈ Matrix.unitaryGroup (X × A) ℂ := kron_unitary _ (hA.eigenvectorUnitary).2
  set C : K → Matrix (X × A) (X × A) ℂ := fun k => star Q * E.U k * V with hCdef
  have hC : ∀ k, C k ∈ Matrix.unitaryGroup (X × A) ℂ := fun k =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem (hR.eigenvectorUnitary).2) (hU k)) hVu
  set d : X → X × A → ℝ := fun x j => if j.1 = x then μ j.2 else 0 with hd
  have hdiag : star Q * rho0 * Q = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    have := hR.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have central : ∀ x i l, ∑ k, (E.p k : ℂ) * ∑ j, C k i j * (d x j : ℂ) * conj (C k l j)
      = if i = l then (lam i : ℂ) else 0 := by
    intro x i l
    have e1 : star Q * rho0 * Q = ∑ k, (E.p k : ℂ) •
        (C k * Matrix.diagonal (fun j => (d x j : ℂ)) * (C k).conjTranspose) := by
      rw [← hx x, encrypt, kron_decomp anc hA x]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hCdef,
        Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rfl
    have e2 := congrFun (congrFun e1 i) l
    rw [hdiag] at e2
    simp only [Matrix.sum_apply, Matrix.smul_apply, conj_diag_apply, smul_eq_mul] at e2
    rw [← e2, Matrix.diagonal_apply]
    simp
  have hd0 : ∀ x j, 0 ≤ d x j := fun x j => by
    simp only [hd]; split_ifs
    · exact hμ0 _
    · exact le_refl _
  -- upper bound
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  have hup := upper_entropy (fun i (kj : K × (X × A)) =>
      ((Real.sqrt (E.p kj.1 * d x0 kj.2) : ℝ) : ℂ) * C kj.1 i kj.2) lam
      (fun kj => E.p kj.1 * d x0 kj.2)
      (by
        intro i l
        rw [← central x0 i l, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, Complex.conj_ofReal]
        have hw : ((Real.sqrt (E.p k * d x0 j) : ℝ) : ℂ) * ((Real.sqrt (E.p k * d x0 j) : ℝ) : ℂ)
            = (E.p k : ℂ) * (d x0 j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hp0 k) (hd0 x0 j))]; push_cast; ring
        linear_combination (C k i j * conj (C k l j)) * hw)
      (by
        intro kj
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [← Finset.mul_sum, col_norm _ (hC kj.1), Real.sq_sqrt (mul_nonneg (hp0 _) (hd0 _ _)),
          mul_one])
  have hdsum : ∑ j, d x0 j = 1 := by
    simp only [hd, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']; simp [hμ1]
  have hdphi : ∑ j, negMulLog (d x0 j) = ∑ a, negMulLog (μ a) := by
    simp only [hd, Fintype.sum_prod_type, apply_ite negMulLog, negMulLog_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']; simp
  rw [negMulLog_sum_split (fun k => E.p k) (d x0) hp1 hdsum, hdphi] at hup
  -- lower bound
  set c : ℝ := (Fintype.card X : ℝ) with hc
  have hcpos : 0 < c := by simp [hc, Fintype.card_pos]
  have hlow := lower_entropy (fun k i j => ‖C k i j‖ ^ 2) E.p (fun j => c⁻¹ * μ j.2) lam
    (fun _ _ _ => sq_nonneg _) (fun k i => row_norm _ (hC k) i) (fun k j => col_norm _ (hC k) j)
    hp0 hp1 (fun j => mul_nonneg (inv_nonneg.mpr hcpos.le) (hμ0 _))
    (by
      intro i
      have hreal : ∀ x, lam i = ∑ k, E.p k * ∑ j, ‖C k i j‖ ^ 2 * d x j := by
        intro x
        have h1 := central x i i
        simp only [if_true] at h1
        have h2 : ((∑ k, E.p k * ∑ j, ‖C k i j‖ ^ 2 * d x j : ℝ) : ℂ) = (lam i : ℂ) := by
          rw [← h1]; push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have := normsq_cast (C k i j); push_cast at this
          rw [this, Complex.star_def]; ring
        exact_mod_cast h2.symm
      have hav : lam i = c⁻¹ * ∑ x : X, lam i := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc]; field_simp
      rw [hav]
      conv_lhs => arg 2; arg 2; ext x; rw [hreal x]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hdx : ∀ j : X × A, ∑ x : X, ‖C k i j‖ ^ 2 * d x j = ‖C k i j‖ ^ 2 * μ j.2 := by
        intro j; rw [← Finset.mul_sum]; congr 1; simp [hd]
      simp only [hdx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring)
  have hnu : ∑ j : X × A, negMulLog (c⁻¹ * μ j.2) = Real.log c + ∑ a, negMulLog (μ a) := by
    rw [Fintype.sum_prod_type]
    simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hc]
    simp only [negMulLog, Real.log_inv]
    rw [← Finset.sum_mul, hμ1]
    field_simp
  rw [hnu] at hlow
  linarith

lemma keyEntropy_eq {K : Type*} [Fintype K] (p : K → ℝ) :
    keyEntropy p = (∑ k, negMulLog (p k)) / Real.log 2 := by
  unfold keyEntropy
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · simp [h]
  · simp only [negMulLog]; ring

theorem bits_bound {m a N : ℕ}
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits m × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits m × Qubits a) (Qubits m × Qubits a) ℂ))
    (h : PQC (classicalSource (Qubits m)) E anc rho0) :
    (m : ℝ) ≤ keyEntropy E.p := by
  have hc := core E anc rho0 h
  rw [keyEntropy_eq, le_div_iff₀ (Real.log_pos one_lt_two)]
  have : Real.log (Fintype.card (Qubits m)) = m * Real.log 2 := by
    simp [Real.log_pow]
  linarith

lemma entropy_le_log {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    ∑ k, negMulLog (p k) ≤ Real.log N := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hp1
    · exact h
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hj := jensen_sub (fun _ : Fin N => (N : ℝ)⁻¹) p (fun _ => inv_nonneg.mpr hNr.le)
    (by simp [Finset.sum_const, Finset.card_univ]; field_simp; rfl) hp0
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp1, mul_one] at hj
  simp only [negMulLog, Real.log_inv] at hj
  have : (N : ℝ)⁻¹ * ∑ k, -p k * Real.log (p k) ≤ (N : ℝ)⁻¹ * Real.log N := by linarith
  have h2 := (mul_le_mul_iff_of_pos_left (inv_pos.mpr hNr)).mp this
  simpa [negMulLog] using h2

lemma ket_mem_real {n : ℕ} (x : Qubits n) : ket x ∈ realProductSource n := by
  refine ⟨fun j => if x j then Real.pi / 2 else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  · ext b
    simp only [realProductVector, ket, EuclideanSpace.single_apply]
    by_cases h : b = x
    · subst h
      rw [if_pos rfl]; symm; apply Finset.prod_eq_one; intro j _
      by_cases hb : b j <;> simp [hb]
    · obtain ⟨j, hj⟩ : ∃ j, b j ≠ x j := by
        by_contra hc; exact h (funext fun j => not_not.mp fun hj => hc ⟨j, hj⟩)
      rw [if_neg h]; symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      cases hb : b j <;> cases hx : x j <;> simp_all

theorem real_bound (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (realProductSource n) E anc rho0) :
    (n : ℝ) ≤ keyEntropy E.p ∧ 2 ^ n ≤ N := by
  have hc : PQC (classicalSource (Qubits n)) E anc rho0 := by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    rintro psi ⟨x, rfl⟩
    exact h.2.2.2 _ (ket_mem_real x)
  have h1 := bits_bound E anc rho0 hc
  refine ⟨h1, ?_⟩
  have h2 := entropy_le_log E.p h.1.1 h.1.2.1
  rw [keyEntropy_eq, le_div_iff₀ (Real.log_pos one_lt_two)] at h1
  have h3 : Real.log ((2 : ℝ) ^ n) ≤ Real.log N := by rw [Real.log_pow]; linarith
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; have := h.1.2.1; simp at this
    · exact_mod_cast h0
  have := (Real.log_le_log_iff (by positivity) hN).mp h3
  exact_mod_cast this

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P18
open scoped ComplexConjugate

section
variable {K Q A : Type*} [Fintype K] [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]

noncomputable def Lam (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ) :
    Matrix Q Q ℂ →ₗ[ℂ] Matrix (Q × A) (Q × A) ℂ where
  toFun X := encrypt E (Matrix.kronecker X anc)
  map_add' X Y := by
    simp only [Matrix.kronecker, Matrix.add_kronecker, encrypt, Matrix.mul_add, Matrix.add_mul,
      smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.kronecker, Matrix.smul_kronecker, encrypt, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _

lemma Lam_apply (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ) (X : Matrix Q Q ℂ) :
    Lam E anc X = encrypt E (Matrix.kronecker X anc) := rfl

lemma pd_ket (y : Q) : pureDensity (ket y) = Matrix.single y y (1 : ℂ) := by
  ext a b
  simp [pureDensity, ket, Matrix.single_apply, EuclideanSpace.single_apply]
  by_cases h1 : a = y <;> by_cases h2 : b = y <;> simp_all [eq_comm]

lemma Lam_single (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ)
    (rho0 : Matrix (Q × A) (Q × A) ℂ)
    (h : ∀ ψ : EuclideanSpace ℂ Q, IsState ψ → encrypt E (Matrix.kronecker (pureDensity ψ) anc) = rho0)
    (y z : Q) : Lam E anc (Matrix.single y z 1) = if y = z then rho0 else 0 := by
  by_cases hyz : y = z
  · subst hyz
    rw [if_pos rfl, ← pd_ket, Lam_apply]
    apply h
    simp [IsState, ket]
  rw [if_neg hyz]
  set c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hc
  have hc2 : c * c = 1 / 2 := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hcr : conj c = c := Complex.conj_ofReal _
  -- two test vectors
  let ψ : ℂ → EuclideanSpace ℂ Q := fun t => WithLp.toLp 2 (fun w =>
    c * ((if w = y then 1 else 0) + t * (if w = z then 1 else 0)))
  have hstate : ∀ t : ℂ, ‖t‖ = 1 → IsState (ψ t) := by
    intro t ht
    unfold IsState
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    rw [Fintype.sum_eq_add y z hyz]
    · simp only [ψ, if_pos rfl, if_neg hyz, if_neg (Ne.symm hyz)]
      simp only [mul_zero, add_zero, zero_add, mul_one, norm_mul, ht, hc]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
      simp only [if_true, norm_one, mul_one, inv_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      norm_num
    · intro w ⟨h1, h2⟩
      simp [ψ, h1, h2]
  have hpd : ∀ t : ℂ, ‖t‖ = 1 → pureDensity (ψ t) = (1/2 : ℂ) • (Matrix.single y y 1 + Matrix.single z z 1
      + conj t • Matrix.single y z 1 + t • Matrix.single z y 1) := by
    intro t ht
    have hzy : z ≠ y := Ne.symm hyz
    have htt : t * conj t = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; simp
    ext a b
    simp only [pureDensity, ψ, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, map_mul, map_add, hcr, smul_eq_mul]
    have tri : ∀ w : Q, w = y ∨ w = z ∨ (w ≠ y ∧ w ≠ z ∧ y ≠ w ∧ z ≠ w) := by
      intro w
      by_cases h1 : w = y
      · exact Or.inl h1
      by_cases h2 : w = z
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨h1, h2, Ne.symm h1, Ne.symm h2⟩)
    rcases tri a with rfl | rfl | ⟨a1, a2, a3, a4⟩ <;>
    rcases tri b with rfl | rfl | ⟨b1, b2, b3, b4⟩ <;>
      simp_all
    all_goals first
      | linear_combination (t * starRingEnd ℂ t - 2) * hc2 + (1/2 : ℂ) * htt
      | linear_combination (t * starRingEnd ℂ t) * hc2 + (1/2 : ℂ) * htt
      | linear_combination (starRingEnd ℂ t) * hc2
      | linear_combination t * hc2
      | linear_combination hc2
      | linear_combination (2:ℂ) * hc2
  have hdiag : ∀ w : Q, Lam E anc (Matrix.single w w 1) = rho0 := by
    intro w; rw [← pd_ket, Lam_apply]; apply h; simp [IsState, ket]
  have e1 := h (ψ 1) (hstate 1 (by simp))
  have e2 := h (ψ Complex.I) (hstate Complex.I (by simp))
  rw [hpd 1 (by simp), ← Lam_apply] at e1
  rw [hpd Complex.I (by simp), ← Lam_apply] at e2
  simp only [map_smul, map_add, hdiag] at e1 e2
  ext i l
  have f1 := congrFun (congrFun e1 i) l
  have f2 := congrFun (congrFun e2 i) l
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_one, one_mul, Complex.conj_I,
    Matrix.zero_apply] at f1 f2 ⊢
  linear_combination f1 + Complex.I * f2 + (Lam E anc (Matrix.single y z 1) i l / 2 -
    Lam E anc (Matrix.single z y 1) i l / 2) * Complex.I_sq

lemma Lam_rank1 (E : KeyedUnitaryEnsemble K (Q × A)) (anc : Matrix A A ℂ)
    (rho0 : Matrix (Q × A) (Q × A) ℂ)
    (h : ∀ ψ : EuclideanSpace ℂ Q, IsState ψ → encrypt E (Matrix.kronecker (pureDensity ψ) anc) = rho0)
    (u v : Q → ℂ) :
    Lam E anc (Matrix.of fun a b => u a * conj (v b)) = (∑ y, u y * conj (v y)) • rho0 := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun a b => u a * conj (v b))]
  have hs : ∀ y z : Q, Matrix.single y z ((Matrix.of fun a b => u a * conj (v b)) y z)
      = (u y * conj (v z)) • Matrix.single y z (1 : ℂ) := by
    intro y z; rw [Matrix.smul_single, smul_eq_mul, mul_one]; rfl
  simp only [hs, map_sum, map_smul, Lam_single E anc rho0 h, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_smul]
end

section constr
variable {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]

lemma star_ite' (c : Prop) [Decidable c] (a : ℂ) :
    star (if c then a else 0) = if c then star a else 0 := by
  split_ifs <;> simp

noncomputable def Gk (U : Matrix (Q × A) (Q × A) ℂ) : Matrix ((Q × Q) × A) ((Q × Q) × A) ℂ :=
  fun i j => if i.1.1 = j.1.1 then U (i.1.2, i.2) (j.1.2, j.2) else 0

lemma Gk_conj_apply (U : Matrix (Q × A) (Q × A) ℂ) (Z : Matrix ((Q × Q) × A) ((Q × Q) × A) ℂ)
    (i l : (Q × Q) × A) :
    (Gk U * Z * (Gk U).conjTranspose) i l =
      (U * (Matrix.of fun (p q : Q × A) => Z ((i.1.1, p.1), p.2) ((l.1.1, q.1), q.2)) *
        U.conjTranspose)
        (i.1.2, i.2) (l.1.2, l.2) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Gk, Fintype.sum_prod_type, Matrix.of_apply]
  simp only [ite_mul, zero_mul, star_ite', star_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero]

lemma Gk_unitary (U : Matrix (Q × A) (Q × A) ℂ) (hU : U ∈ Matrix.unitaryGroup (Q × A) ℂ) :
    Gk U ∈ Matrix.unitaryGroup ((Q × Q) × A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
  ext i l
  have e := congrFun (congrFun hU' (i.1.2, i.2)) (l.1.2, l.2)
  simp only [Matrix.mul_apply, Matrix.star_apply, Gk, Fintype.sum_prod_type] at e ⊢
  simp only [star_ite', ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [e]
  obtain ⟨⟨r, s⟩, b⟩ := i
  obtain ⟨⟨r', s'⟩, b'⟩ := l
  simp only [Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all
end constr

section bell
variable {n : ℕ}

lemma psum {R : Type*} [CommSemiring R] {n : ℕ} (f : Fin n → Bool → R) :
    ∏ j, ∑ b, f j b = ∑ x : Fin n → Bool, ∏ j, f j (x j) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

noncomputable def chi (x r : Qubits n) : ℂ := ∏ j, if (x j && r j) then -1 else 1
def xorb (r x : Qubits n) : Qubits n := fun j => xor (r j) (x j)
noncomputable def cn (n : ℕ) : ℂ := (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)

noncomputable def Bm (n : ℕ) : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ :=
  fun rs x => cn n * chi x.1 rs.1 * (if rs.2 = xorb rs.1 x.2 then 1 else 0)

lemma chi_conj (x r : Qubits n) : conj (chi x r) = chi x r := by
  simp only [chi, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma chi_sq (x r : Qubits n) : chi x r * chi x r = 1 := by
  simp only [chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> simp

lemma char_sum (x x' : Qubits n) :
    ∑ r, chi x r * chi x' r = if x = x' then (2 : ℂ) ^ n else 0 := by
  simp only [chi, ← Finset.prod_mul_distrib]
  rw [← psum (fun j b => (if (x j && b) then (-1 : ℂ) else 1) * (if (x' j && b) then -1 else 1))]
  have : ∀ j, ∑ b : Bool, (if (x j && b) then (-1 : ℂ) else 1) * (if (x' j && b) then -1 else 1)
      = if x j = x' j then 2 else 0 := by
    intro j; cases x j <;> cases x' j <;> simp [Fintype.sum_bool] <;> norm_num
  simp only [this]
  rw [Finset.prod_ite_zero]
  by_cases h : x = x'
  · subst h; simp
  · rw [if_neg h, if_neg]; intro h'; exact h (funext fun i => h' i (Finset.mem_univ i))

lemma cn_sq (n : ℕ) : cn n * cn n = ((2 : ℂ) ^ n)⁻¹ := by
  rw [cn, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

lemma xorb_left (r a b : Qubits n) : xorb r a = xorb r b ↔ a = b := by
  constructor
  · intro h; funext j; have := congrFun h j; simp [xorb] at this; exact this
  · rintro rfl; rfl

lemma xorb_right (r r' a : Qubits n) : xorb r a = xorb r' a ↔ r = r' := by
  constructor
  · intro h; funext j; have := congrFun h j; simp [xorb] at this; exact this
  · rintro rfl; rfl

lemma hs2 (a b : ℂ) (u v : Qubits n) :
    ∑ s, (a * if s = u then 1 else 0) * (b * if s = v then 1 else 0) = if u = v then a * b else 0 := by
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp [eq_comm]

lemma cn_conj (n : ℕ) : conj (cn n) = cn n := Complex.conj_ofReal _
lemma cn_star (n : ℕ) : star (cn n) = cn n := Complex.conj_ofReal _
lemma chi_star (x r : Qubits n) : star (chi x r) = chi x r := chi_conj x r

lemma Bm_unitary (n : ℕ) : Bm n ∈ Matrix.unitaryGroup (Qubits n × Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x x'
  simp only [Matrix.mul_apply, Matrix.star_apply, Bm, Fintype.sum_prod_type, star_mul', star_ite',
    star_one, hs2, xorb_left, cn_star, chi_star]
  obtain ⟨x1, x2⟩ := x
  obtain ⟨x1', x2'⟩ := x'
  by_cases h2 : x2 = x2'
  · subst h2
    simp only [if_true]
    have : ∀ r, cn n * chi x1 r * (cn n * chi x1' r) = (cn n * cn n) * (chi x1 r * chi x1' r) := by
      intro r; ring
    simp only [this, ← Finset.mul_sum, char_sum, cn_sq, Matrix.one_apply, Prod.mk.injEq, and_true]
    split_ifs <;> simp
  · simp only [h2, if_false, Finset.sum_const_zero, Matrix.one_apply, Prod.mk.injEq, and_false]

lemma Bm_inner (x : Qubits n × Qubits n) (r r' : Qubits n) :
    ∑ s, Bm n (r, s) x * conj (Bm n (r', s) x) = if r = r' then ((2 : ℂ) ^ n)⁻¹ else 0 := by
  simp only [Bm, map_mul, apply_ite (starRingEnd ℂ), map_one, map_zero, chi_conj, cn_conj, hs2,
    xorb_right]
  split_ifs with h
  · subst h
    rw [← cn_sq]
    linear_combination (cn n * cn n) * chi_sq x.1 r
  · rfl
end bell

open scoped ComplexOrder in
lemma smi_density (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    IsDensityMatrix (sourceMixedIdentity I) := by
  refine ⟨?_, ?_⟩
  · unfold sourceMixedIdentity
    apply Matrix.PosSemidef.smul Matrix.PosSemidef.one
    have : ((Fintype.card I : ℂ)⁻¹) = (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.zero_le_real.mpr (by positivity)
  · unfold sourceMixedIdentity
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

lemma kron_unitary2 {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (V : Matrix X X ℂ) (W : Matrix A A ℂ) (hV : V ∈ Matrix.unitaryGroup X ℂ)
    (hW : W ∈ Matrix.unitaryGroup A ℂ) :
    Matrix.kronecker V W ∈ Matrix.unitaryGroup (X × A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hW' := Matrix.mem_unitaryGroup_iff'.mp hW
  have hV' := Matrix.mem_unitaryGroup_iff'.mp hV
  simp only [Matrix.kronecker, Matrix.star_eq_conjTranspose] at hW' hV' ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV', hW', Matrix.one_kronecker_one]

open scoped ComplexOrder in
lemma redOut_density {n a : ℕ} (rho0 : Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ)
    (h : IsDensityMatrix rho0) : IsDensityMatrix (reductionOutput rho0) := by
  have hs := smi_density (Qubits n)
  refine ⟨?_, ?_⟩
  · have e : reductionOutput rho0 = (Matrix.kroneckerMap (· * ·) (sourceMixedIdentity (Qubits n)) rho0).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
      ext ⟨⟨r, s⟩, b⟩ ⟨⟨r', s'⟩, b'⟩; rfl
    rw [e]
    exact (hs.1.kronecker h.1).submatrix _
  · have t1 := hs.2
    have t2 := h.2
    simp only [Matrix.trace, Matrix.diag, reductionOutput, Fintype.sum_prod_type] at t1 t2 ⊢
    simp only [← Finset.mul_sum, t1, t2, mul_one, one_mul]

theorem thm52 (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (allPure (Qubits n)) E anc rho0) :
    ∃ Eprime : KeyedUnitaryEnsemble (Fin N) ((Qubits n × Qubits n) × Qubits a),
      Eprime.p = E.p ∧
      PQC (classicalSource (Qubits n × Qubits n)) Eprime anc (reductionOutput rho0) := by
  obtain ⟨⟨hp0, hp1, hU⟩, hanc, hrho, hS⟩ := h
  have hpure : ∀ ψ : EuclideanSpace ℂ (Qubits n), IsState ψ →
      encrypt E (Matrix.kronecker (pureDensity ψ) anc) = rho0 := fun ψ hψ => (hS ψ hψ).2
  refine ⟨⟨E.p, fun k => Gk (E.U k) * Matrix.kronecker (Bm n) 1⟩, rfl,
    ⟨hp0, hp1, fun k => Submonoid.mul_mem _ (Gk_unitary _ (hU k))
      (kron_unitary2 _ _ (Bm_unitary n) (Submonoid.one_mem _))⟩, hanc, redOut_density rho0 hrho, ?_⟩
  rintro psi ⟨x, rfl⟩
  refine ⟨by simp [IsState, ket], ?_⟩
  have hB : Matrix.kronecker (Bm n) 1 * Matrix.kronecker (pureDensity (ket x)) anc *
      (Matrix.kronecker (Bm n) (1 : Matrix (Qubits a) (Qubits a) ℂ)).conjTranspose =
      Matrix.kronecker (Matrix.of fun p q => Bm n p x * conj (Bm n q x)) anc := by
    simp only [Matrix.kronecker]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, one_mul, mul_one]
    congr 1
    ext p q
    simp [Matrix.mul_apply, pureDensity, ket, EuclideanSpace.single_apply, Matrix.conjTranspose_apply]
  ext i l
  simp only [encrypt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have e1 : ∀ k, (Gk (E.U k) * Matrix.kronecker (Bm n) (1 : Matrix (Qubits a) (Qubits a) ℂ) *
      Matrix.kronecker (pureDensity (ket x)) anc *
      (Gk (E.U k) * Matrix.kronecker (Bm n) (1 : Matrix (Qubits a) (Qubits a) ℂ)).conjTranspose) i l =
      (E.U k * Matrix.kronecker (Matrix.of fun s s' => Bm n (i.1.1, s) x * conj (Bm n (l.1.1, s') x)) anc
        * (E.U k).conjTranspose) (i.1.2, i.2) (l.1.2, l.2) := by
    intro k
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (Gk _), Matrix.mul_assoc (Gk _), ← Matrix.mul_assoc _ _ (Gk _).conjTranspose,
      hB, ← Matrix.mul_assoc, Gk_conj_apply]
    rfl
  simp only [e1]
  have e2 := congrFun (congrFun (Lam_rank1 E anc rho0 hpure (fun s => Bm n (i.1.1, s) x)
    (fun s => Bm n (l.1.1, s) x)) (i.1.2, i.2)) (l.1.2, l.2)
  rw [Lam_apply] at e2
  simp only [encrypt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e2
  rw [e2, Bm_inner]
  simp only [reductionOutput, sourceMixedIdentity, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> push_cast <;> ring

theorem cor54 (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (allPure (Qubits n)) E anc rho0) :
    2 * (n : ℝ) ≤ keyEntropy E.p ∧ 2 ^ (2 * n) ≤ N := by
  obtain ⟨E', hp, hc⟩ := thm52 n a N E anc rho0 h
  have h1 := core E' anc _ hc
  rw [hp] at h1
  have hcard : Real.log (Fintype.card (Qubits n × Qubits n)) = (2 * n : ℝ) * Real.log 2 := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← pow_add, Real.log_pow]; push_cast; ring
  rw [hcard] at h1
  refine ⟨?_, ?_⟩
  · rw [keyEntropy_eq, le_div_iff₀ (Real.log_pos one_lt_two)]; exact h1
  · have h2 := entropy_le_log E.p h.1.1 h.1.2.1
    have h3 : Real.log ((2 : ℝ) ^ (2 * n)) ≤ Real.log N := by
      rw [Real.log_pow]; push_cast; linarith
    have hN : (0 : ℝ) < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0; have := h.1.2.1; simp at this
      · exact_mod_cast h0
    have := (Real.log_le_log_iff (by positivity) hN).mp h3
    exact_mod_cast this

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P18
open scoped ComplexConjugate

lemma psumG {R κ : Type*} [CommSemiring R] [Fintype κ] [DecidableEq κ] {n : ℕ} (f : Fin n → κ → R) :
    ∏ j, ∑ b, f j b = ∑ x : Fin n → κ, ∏ j, f j (x j) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma pauli_complete (b d y z : Bool) :
    ∑ s : Fin 4, (sourcePauli s).mat b y * conj ((sourcePauli s).mat d z) =
      if b = d ∧ y = z then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases b <;> cases d <;> cases y <;> cases z <;>
    simp [sourcePauli, Stabilizer.Pauli.mat, pauliX, pauliY, pauliZ] <;> norm_num

lemma twirl_entry {n : ℕ} (ρ : Matrix (Qubits n) (Qubits n) ℂ) (b d : Qubits n) :
    encrypt (fullPauli n) ρ b d = ∑ y, ∑ z, ρ y z *
      ∏ j, ∑ s : Fin 4, ((1/4 : ℂ) * ((sourcePauli s).mat (b j) (y j) *
        conj ((sourcePauli s).mat (d j) (z j)))) := by
  simp_rw [psumG]
  simp only [encrypt, fullPauli, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Stabilizer.PauliString.toMatrix, Matrix.of_apply,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_prod,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext z; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun X _ => ?_
  simp only [ZMod.val_zero, pow_zero, one_mul, star_prod, Complex.star_def]
  push_cast
  have h4 : ((2:ℂ) ^ (2 * n))⁻¹ = (1/4) ^ n := by
    rw [pow_mul, one_div, inv_pow]; norm_num
  rw [h4]; ring

lemma twirl {n : ℕ} (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    encrypt (fullPauli n) ρ = ρ.trace • sourceMixedIdentity (Qubits n) := by
  ext b d
  rw [twirl_entry]
  simp only [← Finset.mul_sum, pauli_complete, mul_ite, mul_zero]
  have hprod : ∀ y z : Qubits n, (∏ j, if b j = d j ∧ y j = z j then (1/4 : ℂ) * 2 else 0) =
      if b = d ∧ y = z then ((1/2 : ℂ)) ^ n else 0 := by
    intro y z
    rw [Finset.prod_ite_zero]
    have hc : (∀ j ∈ Finset.univ, b j = d j ∧ y j = z j) ↔ (b = d ∧ y = z) := by
      simp [funext_iff, forall_and]
    by_cases hh : b = d ∧ y = z
    · rw [if_pos (hc.mpr hh), if_pos hh, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    · rw [if_neg (fun h' => hh (hc.mp h')), if_neg hh]
  simp only [hprod]
  simp only [sourceMixedIdentity, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  split_ifs
  · rw [Finset.sum_mul]; push_cast; refine Finset.sum_congr rfl fun y _ => ?_
    rw [one_div, inv_pow, mul_one]
  · simp

lemma pauli_unit_site (s : Fin 4) (b d : Bool) :
    ∑ y : Bool, star ((sourcePauli s).mat y b) * (sourcePauli s).mat y d = if b = d then 1 else 0 := by
  fin_cases s <;> cases b <;> cases d <;>
    simp [sourcePauli, Stabilizer.Pauli.mat, pauliX, pauliY, pauliZ, Fintype.sum_bool]

lemma fullPauli_unitary {n : ℕ} (x : Fin n → Fin 4) :
    (fullPauli n).U x ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext b d
  have h2 : (star ((fullPauli n).U x) * (fullPauli n).U x) b d =
      ∏ j, ∑ y : Bool, star ((sourcePauli (x j)).mat y (b j)) * (sourcePauli (x j)).mat y (d j) := by
    rw [psumG]
    simp only [fullPauli, Matrix.mul_apply, Matrix.star_apply, Stabilizer.PauliString.toMatrix,
      Matrix.of_apply, star_mul', star_prod, Finset.prod_mul_distrib]
    simp
  rw [h2]
  simp only [pauli_unit_site]
  rw [Finset.prod_ite_zero]
  simp only [Matrix.one_apply, Finset.mem_univ, true_implies, Finset.prod_const_one]
  by_cases h : b = d
  · subst h; simp
  · have : ¬ ∀ i, b i = d i := fun h' => h (funext h')
    simp [this, h]

lemma trace_pd {I : Type*} [Fintype I] (ψ : EuclideanSpace ℂ I) (h : IsState ψ) :
    (pureDensity ψ).trace = 1 := by
  unfold IsState at h
  have h2 : ‖ψ‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h2
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.of_apply]
  have : ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h2]; simp
  rw [← this]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

lemma fullPauli_entropy (n : ℕ) : keyEntropy (fullPauli n).p = 2 * (n : ℝ) := by
  rw [keyEntropy_eq]
  simp only [fullPauli, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, nsmul_eq_mul, negMulLog, Real.log_inv, Real.log_pow]
  have : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h4 : ((4 : ℕ) : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  push_cast at h4 ⊢
  rw [h4]
  field_simp

theorem solution (n : ℕ) :
    (∃ E : KeyedUnitaryEnsemble (Fin n → Fin 4) (Qubits n), E = fullPauli n ∧
      BareRandomizes (allPure (Qubits n)) E (sourceMixedIdentity (Qubits n)) ∧
      keyEntropy E.p = 2 * (n : ℝ) ∧
      ∀ rho : (Matrix (Qubits n) (Qubits n) ℂ), IsDensityMatrix rho →
        encrypt E rho = sourceMixedIdentity (Qubits n)) ∧
    (∀ (a N : ℕ) (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
      (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ)),
      ExactSourceRandomization (allPure (Qubits n)) E anc rho0 → 2 * (n : ℝ) ≤ keyEntropy E.p) := by
  refine ⟨⟨fullPauli n, rfl, ⟨⟨fun _ => ?_, ?_, fullPauli_unitary⟩, smi_density _, ?_⟩,
    fullPauli_entropy n, ?_⟩, fun a N E anc rho0 h => (cor54 n a N E anc rho0 h).1⟩
  · simp [fullPauli]
  · simp only [fullPauli, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul]
    have h4 : ((4 : ℕ) : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
    push_cast at h4 ⊢
    rw [h4]; field_simp
  · intro psi hpsi
    refine ⟨hpsi, ?_⟩
    rw [twirl, trace_pd psi hpsi, one_smul]
  · intro rho hrho
    rw [twirl, hrho.2, one_smul]
