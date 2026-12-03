-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_dvr_lift
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:03:59.34807+00:00
-- url     : https://prove2.me/submissions/a9cdcee2-be09-49b8-ae9a-395e39e8bc69

import Definitions.hex_b2.hex_bd.Def_HodgeComputerFPT_GlobalOneForm_RegDvrLift
import Definitions.hex_a5.hex_f3.Def_HodgeComputerFPT_GlobalOneForm_RegPrepAPI
import Definitions.hex_d0.hex_16.Def_HodgeComputerFPT_GlobalOneForm_RegBundleDvr
import Theorems.hex_86.hex_9f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_reg_dvr_helpers

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct
open FptNormContactSeed FptNormContactMap FptCechOmegaLift

namespace FptGlobalOneForm

section RegDvrLiftProof

private abbrev dvr_lift_etaL_comp := @RegDvrHelpersBundle.dvr_lift_etaL_comp HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_dvr_helpers

private abbrev dvr_lift_etaL_gl_equiv := @RegDvrHelpersBundle.dvr_lift_etaL_gl_equiv HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_dvr_helpers

private abbrev dvr_lift_etaL_finish := @RegDvrHelpersBundle.dvr_lift_etaL_finish HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_reg_dvr_helpers

private lemma Q2_L_ne_zero : Q2_L ≠ 0 := by
  intro h0
  have hunit : IsUnit h_L := FptPurityBadLocus.isRelPrime_Q2_L_h_L (by rw [h0]; exact dvd_zero _) dvd_rfl
  obtain ⟨u, hu⟩ := hunit
  have hmul : h_L * u.inv = 1 := by rw [← hu]; exact u.val_inv
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) LGamma => p.coeff 0) hmul
  rw [MvPolynomial.coeff_one, if_pos rfl, MvPolynomial.coeff_mul] at hcoeff
  have h00 : h_L.coeff 0 = 0 := by
    by_contra hne
    have hdeg := (polyCurveH_isHomogeneous (fun j => algebraMap ZPoly LGamma (zVars j))) hne
    simp at hdeg
  have hsum0 : ∑ x ∈ Finset.antidiagonal (0 : Fin 4 →₀ ℕ), h_L.coeff x.1 * u.inv.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hx1 : x.1 = 0 := (add_eq_zero.mp hx).1
    rw [hx1, h00, zero_mul]
  rw [hsum0] at hcoeff
  exact zero_ne_one hcoeff

private lemma h_L_ne_zero : h_L ≠ 0 := by
  intro h0
  have hunit : IsUnit Q2_L := FptPurityBadLocus.isRelPrime_Q2_L_h_L dvd_rfl (by rw [h0]; exact dvd_zero _)
  obtain ⟨u, hu⟩ := hunit
  have hmul : Q2_L * u.inv = 1 := by rw [← hu]; exact u.val_inv
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) LGamma => p.coeff 0) hmul
  rw [MvPolynomial.coeff_one, if_pos rfl, MvPolynomial.coeff_mul] at hcoeff
  have h00 : Q2_L.coeff 0 = 0 := by
    by_contra hne
    have hdeg := (polyQ2_isHomogeneous (fun j => algebraMap ZPoly LGamma (zVars j))) hne
    simp at hdeg
  have hsum0 : ∑ x ∈ Finset.antidiagonal (0 : Fin 4 →₀ ℕ), Q2_L.coeff x.1 * u.inv.coeff x.2 = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hx1 : x.1 = 0 := (add_eq_zero.mp hx).1
    rw [hx1, h00, zero_mul]
  rw [hsum0] at hcoeff
  exact zero_ne_one hcoeff

private noncomputable def laurentToRatFuncAlg (L : Type) [Field L] :
    L[T;T⁻¹] →ₐ[L] RatFunc L :=
  let zF : RatFunc L := algebraMap L[X] (RatFunc L) Polynomial.X
  have hzF : zF ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (IsFractionRing.injective L[X] (RatFunc L) (h0.trans (map_zero _).symm))
  AddMonoidAlgebra.lift L (RatFunc L) ℤ
    { toFun := fun n => zF ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add₀ hzF] }

private lemma laurentToRatFuncAlg_C (L : Type) [Field L] (a : L) :
    laurentToRatFuncAlg L (LaurentPolynomial.C a) = algebraMap L (RatFunc L) a :=
  (laurentToRatFuncAlg L).commutes a

private lemma laurentToRatFuncAlg_T (L : Type) [Field L] (n : ℤ) :
    laurentToRatFuncAlg L (LaurentPolynomial.T n) =
      (algebraMap L[X] (RatFunc L) Polynomial.X) ^ n := by
  unfold laurentToRatFuncAlg
  rw [show LaurentPolynomial.T n = AddMonoidAlgebra.single n (1 : L) from rfl,
    AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, one_smul]

private lemma laurentToRatFuncAlg_toLaurent (L : Type) [Field L] (p : L[X]) :
    laurentToRatFuncAlg L (Polynomial.toLaurent p) = algebraMap L[X] (RatFunc L) p := by
  induction p using Polynomial.induction_on' with
  | add u v hu hv => simp only [map_add, hu, hv]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, Polynomial.toLaurent_C, map_pow, map_pow,
      Polynomial.toLaurent_X, laurentToRatFuncAlg_C, laurentToRatFuncAlg_T, zpow_one,
      IsScalarTower.algebraMap_apply L L[X] (RatFunc L), ← map_pow, ← map_mul]
    rfl

private lemma dvr_lift_etaL_elim_uf
    {F : Type} [Field F] [Algebra LGamma F] (zF : F)
    {Q2' h' H₂L H₃L B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) LGamma}
    (hH₂L_no3 : ∀ e ∈ H₂L.support, e 3 = 0)
    (hH₂L_eq : H₂L = B₂₀ * Q2' + B₂₁ * h')
    (hH₃L_no2 : ∀ e ∈ H₃L.support, e 2 = 0)
    (hH₃L_eq : H₃L = B₃₀ * Q2' + B₃₁ * h') :
    let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
        ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, Polynomial.X, 0] H₂L
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, 0, Polynomial.X] H₃L
    let fF : Fin 2 → MvPolynomial (Fin 2) F := ![dehomF Q2', dehomF h']
    let pF : Fin 2 → Polynomial F := ![p₂F, p₃F]
    let UF : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F) :=
      Matrix.of ![![dehomF B₂₀, dehomF B₂₁], ![dehomF B₃₀, dehomF B₃₁]]
    ∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) (pF i) = ∑ j : Fin 2, UF i j * fF j := by
  intro dehomF p₂F p₃F fF pF UF i
  fin_cases i
  · have haev : Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) p₂F = dehomF H₂L := by
      dsimp only [p₂F, dehomF]
      conv_lhs => rw [H₂L.as_sum]
      conv_rhs => rw [H₂L.as_sum]
      rw [MvPolynomial.eval₂_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have he3 : e 3 = 0 := hH₂L_no3 e he
      rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, RingHom.comp_apply,
        map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp [he3, MvPolynomial.algebraMap_eq]
    change Polynomial.aeval (MvPolynomial.X 0) p₂F = _
    rw [haev, hH₂L_eq, map_add, map_mul, map_mul, Fin.sum_univ_two]
    rfl
  · have haev : Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) p₃F = dehomF H₃L := by
      dsimp only [p₃F, dehomF]
      conv_lhs => rw [H₃L.as_sum]
      conv_rhs => rw [H₃L.as_sum]
      rw [MvPolynomial.eval₂_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have he2 : e 2 = 0 := hH₃L_no2 e he
      rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, RingHom.comp_apply,
        map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, Fin.prod_univ_four]
      simp [he2, MvPolynomial.algebraMap_eq]
    change Polynomial.aeval (MvPolynomial.X 1) p₃F = _
    rw [haev, hH₃L_eq, map_add, map_mul, map_mul, Fin.sum_univ_two]
    rfl

private lemma dvr_lift_etaL_test_hom (M : Matrix (Fin 4) (Fin 4) K) :
    (linChangeHom (M.map (algebraMap K LGamma)) (MvPolynomial.map r1ToLGamma testNumR1)).IsHomogeneous 9 := by
  apply isHomogeneous_linChangeHom (M.map (algebraMap K LGamma))
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hP4 : ((MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R1) ^ 3 * MvPolynomial.X 2).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_X R1 0).pow 3).mul (MvPolynomial.isHomogeneous_X R1 2)
  have hdh : (polyCurveH (fun j => derR1 (zVarsR1 j))).IsHomogeneous 3 := polyCurveH_isHomogeneous _
  have htot : testNumR1.IsHomogeneous 9 := by
    simpa [testNumR1] using ((hQ1.neg).mul hP4).mul hdh
  exact htot.map r1ToLGamma

private lemma exists_dvr_lift_etaL_of_towers
    (D F : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field F]
    [Algebra K D] [Algebra D LGamma] [IsScalarTower K D LGamma] [IsFractionRing D LGamma]
    [Algebra K F] [Algebra D F] [Algebra LGamma F] [Algebra LGamma[X] F] [Algebra LGamma[T;T⁻¹] F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [IsScalarTower K LGamma F] [IsScalarTower D LGamma F]
    [IsScalarTower LGamma LGamma[X] F] [IsScalarTower LGamma LGamma[T;T⁻¹] F]
    [IsScalarTower K LGamma[X] F] [IsScalarTower K LGamma[T;T⁻¹] F] [IsScalarTower LGamma[X] LGamma[T;T⁻¹] F]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F] [IsScalarTower D[X] D[T;T⁻¹] F]
    [IsFractionRing LGamma[X] F] [IsFractionRing LGamma[T;T⁻¹] F]
    [IsFractionRing D[X] F] [IsFractionRing D[T;T⁻¹] F]
    (hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (hF_C : ∀ a : LGamma, algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.C a) = algebraMap LGamma F a)
    (hF_T : algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.T (-37)) =
      (algebraMap LGamma[X] F Polynomial.X)⁻¹ ^ 37)
    (hF_toL : ∀ p : Polynomial LGamma,
      algebraMap LGamma[T;T⁻¹] F (Polynomial.toLaurent p) = algebraMap LGamma[X] F p)
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D))
    (ϖ : D) (hϖ : Irreducible ϖ)
    (M : Matrix (Fin 4) (Fin 4) K) (hM : IsUnit M.det) (m : ℕ) (hm : 3 ≤ m)
    (H₂D : MvPolynomial (Fin 4) D)
    (hH₂_mem : MvPolynomial.map (algebraMap D LGamma) H₂D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (hH₂_hom : H₂D.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂D.support, e 3 = 0)
    (hH₂_mon : H₂D.coeff (Finsupp.single 2 m) = 1)
    (H₃D : MvPolynomial (Fin 4) D)
    (hH₃_mem : MvPolynomial.map (algebraMap D LGamma) H₃D ∈
      Ideal.span ({linChangeHom (M.map (algebraMap K LGamma)) Q2_L,
        linChangeHom (M.map (algebraMap K LGamma)) h_L} : Set (MvPolynomial (Fin 4) LGamma)))
    (hH₃_hom : H₃D.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃D.support, e 2 = 0)
    (hH₃_mon : H₃D.coeff (Finsupp.single 3 m) = 1) :
    ∃ ηD : KaehlerDifferential K D, KaehlerDifferential.map K K D LGamma ηD = etaL := by
  classical
  have : Algebra.FormallyEtale D LGamma :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := LGamma) (nonZeroDivisors D)
  let ML := M.map (algebraMap K LGamma)
  let Q2' := linChangeHom ML Q2_L
  let h' := linChangeHom ML h_L
  let H₂L := MvPolynomial.map (algebraMap D LGamma) H₂D
  let H₃L := MvPolynomial.map (algebraMap D LGamma) H₃D
  have hQ2'_hom : Q2'.IsHomogeneous 2 := isHomogeneous_linChangeHom ML (polyQ2_isHomogeneous _)
  have hh'_hom : h'.IsHomogeneous 3 := isHomogeneous_linChangeHom ML (polyCurveH_isHomogeneous _)
  have hH₂L_hom : H₂L.IsHomogeneous m := hH₂_hom.map (algebraMap D LGamma)
  have hH₃L_hom : H₃L.IsHomogeneous m := hH₃_hom.map (algebraMap D LGamma)
  have hH₂L_no3 : ∀ e ∈ H₂L.support, e 3 = 0 := fun e he =>
    hH₂_no3 e (MvPolynomial.support_map_subset (algebraMap D LGamma) H₂D he)
  have hH₃L_no2 : ∀ e ∈ H₃L.support, e 2 = 0 := fun e he =>
    hH₃_no2 e (MvPolynomial.support_map_subset (algebraMap D LGamma) H₃D he)
  have hH₂L_mon : H₂L.coeff (Finsupp.single 2 m) = 1 := by
    rw [MvPolynomial.coeff_map, hH₂_mon, map_one]
  have hH₃L_mon : H₃L.coeff (Finsupp.single 3 m) = 1 := by
    rw [MvPolynomial.coeff_map, hH₃_mon, map_one]
  obtain ⟨B₂₀, B₂₁, hB₂₀_hom, hB₂₁_hom, hH₂L_eq⟩ :=
    exists_homog_comb_of_mem_span_deg23 hQ2'_hom hh'_hom hH₂L_hom hm hH₂_mem
  obtain ⟨B₃₀, B₃₁, hB₃₀_hom, hB₃₁_hom, hH₃L_eq⟩ :=
    exists_homog_comb_of_mem_span_deg23 hQ2'_hom hh'_hom hH₃L_hom hm hH₃_mem
  obtain ⟨A', hA'_hom, hA'_eq⟩ := exists_artMatL_linChange M hM
  let zF : F := algebraMap LGamma[X] F Polynomial.X
  let dehomF : MvPolynomial (Fin 4) LGamma →+* MvPolynomial (Fin 2) F :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap LGamma F))
      ![1, MvPolynomial.C zF, MvPolynomial.X 0, MvPolynomial.X 1]
  let p₂F : Polynomial F :=
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, Polynomial.X, 0] H₂L
  let p₃F : Polynomial F :=
    MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap LGamma F)) ![1, Polynomial.C zF, 0, Polynomial.X] H₃L
  have ⟨hp₂_mon, hp₂_deg⟩ :=
    eval2_homog_monic_deg (algebraMap LGamma F) 1 zF hH₂L_hom (idx := 0) hH₂L_no3 hH₂L_mon
  have ⟨hp₃_mon, hp₃_deg⟩ :=
    eval2_homog_monic_deg (algebraMap LGamma F) 1 zF hH₃L_hom (idx := 1) hH₃L_no2 hH₃L_mon
  let fF : Fin 2 → MvPolynomial (Fin 2) F := ![dehomF Q2', dehomF h']
  let pF : Fin 2 → Polynomial F := ![p₂F, p₃F]
  let UF : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) F) :=
    Matrix.of ![![dehomF B₂₀, dehomF B₂₁], ![dehomF B₃₀, dehomF B₃₁]]
  have hpF_mon : ∀ i : Fin 2, (pF i).Monic := fun i => by fin_cases i; exact hp₂_mon; exact hp₃_mon
  have hpF_pos : ∀ i : Fin 2, 0 < (pF i).natDegree := fun i => by
    fin_cases i
    · simp only [↓reduceIte, map_one] at hp₂_deg
      change 0 < p₂F.natDegree
      change p₂F.natDegree = m at hp₂_deg
      omega
    · simp only [one_ne_zero, ↓reduceIte, map_one] at hp₃_deg
      change 0 < p₃F.natDegree
      change p₃F.natDegree = m at hp₃_deg
      omega
  have hUF : ∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) (pF i) = ∑ j : Fin 2, UF i j * fF j :=
    dvr_lift_etaL_elim_uf zF hH₂L_no3 hH₂L_eq hH₃L_no2 hH₃L_eq
  let IA : Ideal (MvPolynomial (Fin 2) F) := Ideal.span (Set.range fF)
  let AF := MvPolynomial (Fin 2) F ⧸ IA
  have hmem_pF : ∀ i : Fin 2, Polynomial.aeval (MvPolynomial.X i) (pF i) ∈ IA := fun i => by
    rw [hUF i]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hFin_AF : FiniteDimensional F AF := finiteDimensional_quot_of_monic_univar hpF_mon hmem_pF
  have hJunit : IsUnit (Ideal.Quotient.mk IA
      (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det) :=
    isUnit_jac23_in_affine_quot hQ2'_hom hh'_hom ⟨21, smooth_linChange_C_L M hM 0⟩ hFin_AF
  obtain ⟨_, _, hFinMax, hTraceSum⟩ := isReduced_and_crt_of_unit_jac23 hpF_mon hpF_pos UF hUF hJunit
  let Jinv_AF : AF := hJunit.unit⁻¹.1
  have hJinv_AF : Jinv_AF * Ideal.Quotient.mk IA
      (Matrix.of fun i j : Fin 2 => MvPolynomial.pderiv j (fF i)).det = 1 := hJunit.val_inv_mul
  have hcomp := dvr_lift_etaL_comp (D := D) (F := F) hLF bD ϖ hϖ M hM hm
    hH₂_mem hH₂_hom hH₂_no3 hH₂_mon hH₃_mem hH₃_hom hH₃_no2 hH₃_mon
    A' hA'_hom hA'_eq hFin_AF Jinv_AF hJinv_AF
  obtain ⟨ηSum, ωSum, resPoly, hres_sum, hmap_sum, hresPoly_36⟩ :=
    dvr_lift_etaL_finish (D := D) (F := F) bD M hm
      hH₂L_hom hH₂L_no3 hH₂L_mon hB₂₀_hom hB₂₁_hom hH₂L_eq
      hH₃L_hom hH₃L_no2 hH₃L_mon hB₃₀_hom hB₃₁_hom hH₃L_eq
      A' hA'_hom hA'_eq (linChangeHom ML (MvPolynomial.map r1ToLGamma testNumR1))
      (dvr_lift_etaL_test_hom M)
      hpF_mon hpF_pos hUF hFinMax hTraceSum Jinv_AF hJinv_AF hcomp
  exact dvr_lift_etaL_gl_equiv (D := D) (F := F) hF_C hF_T hF_toL bD M hM A' hA'_eq
    ηSum ωSum resPoly hres_sum hmap_sum hresPoly_36

theorem exists_dvr_lift_etaL
    (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra D LGamma] [IsScalarTower K D LGamma] [IsFractionRing D LGamma]
    (bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)) :
    ∃ ηD : KaehlerDifferential K D, KaehlerDifferential.map K K D LGamma ηD = etaL := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨M, hM, m, hm, ⟨H₂D, hH₂_mem, hH₂_hom, hH₂_no3, hH₂_mon⟩,
      ⟨H₃D, hH₃_mem, hH₃_hom, hH₃_no2, hH₃_mon⟩⟩ :=
    homog_monic_H2_H3_of_relPrime_deg23 (K := K) (D := D) (L := LGamma)
      (polyQ2_isHomogeneous _) (polyCurveH_isHomogeneous _) Q2_L_ne_zero h_L_ne_zero
      FptPurityBadLocus.isRelPrime_Q2_L_h_L
  let F := RatFunc LGamma
  let _ : Algebra D[X] F := ((algebraMap LGamma[X] F).comp (Polynomial.mapRingHom (algebraMap D LGamma))).toAlgebra
  have _ : IsScalarTower K D[X] F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K LGamma F]
    change algebraMap LGamma F (algebraMap K LGamma c) =
      algebraMap LGamma[X] F (Polynomial.map (algebraMap D LGamma) (Polynomial.C (algebraMap K D c)))
    rw [Polynomial.map_C, ← IsScalarTower.algebraMap_apply K D LGamma, Polynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply LGamma LGamma[X] F]
  let _ : Algebra LGamma[T;T⁻¹] F := (laurentToRatFuncAlg LGamma).toRingHom.toAlgebra
  have _ : IsScalarTower LGamma LGamma[T;T⁻¹] F := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap LGamma F a = laurentToRatFuncAlg LGamma (LaurentPolynomial.C a)
    exact (laurentToRatFuncAlg_C LGamma a).symm
  have _ : IsScalarTower K LGamma[T;T⁻¹] F := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K LGamma F, IsScalarTower.algebraMap_apply LGamma LGamma[T;T⁻¹] F,
      ← IsScalarTower.algebraMap_apply K LGamma LGamma[T;T⁻¹]]
  have _ : IsScalarTower LGamma[X] LGamma[T;T⁻¹] F := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap LGamma[X] F p = laurentToRatFuncAlg LGamma (Polynomial.toLaurent p)
    exact (laurentToRatFuncAlg_toLaurent LGamma p).symm
  let _ : Algebra D[T;T⁻¹] F :=
    ((laurentToRatFuncAlg LGamma).toRingHom.comp (FptCech.laurentBaseChangeAlgHom K D LGamma).toRingHom).toAlgebra
  have _ : IsScalarTower K D[T;T⁻¹] F := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K F c = laurentToRatFuncAlg LGamma (FptCech.laurentBaseChangeAlgHom K D LGamma (algebraMap K D[T;T⁻¹] c))
    rw [AlgHom.commutes]; exact IsScalarTower.algebraMap_apply K LGamma[T;T⁻¹] F c
  have hLF : (IsScalarTower.toAlgHom K LGamma[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D LGamma) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F := AlgHom.ext fun _ => rfl
  have _ : IsScalarTower D[X] D[T;T⁻¹] F := IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap LGamma[X] F (Polynomial.map (algebraMap D LGamma) p) =
      laurentToRatFuncAlg LGamma (FptCech.laurentBaseChangeAlgHom K D LGamma (Polynomial.toLaurent p))
    rw [← laurentToRatFuncAlg_toLaurent LGamma]
    congr 1
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [Polynomial.map_add, map_add, hu, hv]
    | monomial k d =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X, FptCech.laurentBaseChangeAlgHom_C, FptCech.laurentBaseChangeAlgHom_T]
  have _ : IsFractionRing D[X] F := isFractionRing_poly_of_isFractionRing (L := LGamma) (fun _ => rfl)
  have _ : IsFractionRing LGamma[T;T⁻¹] F := isFractionRing_laurent_of_poly
  have _ : IsFractionRing D[T;T⁻¹] F := isFractionRing_laurent_of_poly
  have hF_C : ∀ a : LGamma, algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.C a) = algebraMap LGamma F a :=
    fun a => laurentToRatFuncAlg_C LGamma a
  have hF_T : algebraMap LGamma[T;T⁻¹] F (LaurentPolynomial.T (-37)) =
      (algebraMap LGamma[X] F Polynomial.X)⁻¹ ^ 37 := by
    change laurentToRatFuncAlg LGamma (LaurentPolynomial.T (-37)) = _
    rw [laurentToRatFuncAlg_T, zpow_neg]; exact (inv_pow _ 37).symm
  have hF_toL : ∀ p : Polynomial LGamma,
      algebraMap LGamma[T;T⁻¹] F (Polynomial.toLaurent p) = algebraMap LGamma[X] F p :=
    fun p => laurentToRatFuncAlg_toLaurent LGamma p
  exact exists_dvr_lift_etaL_of_towers D F hLF hF_C hF_T hF_toL bD ϖ hϖ M hM m hm
    H₂D hH₂_mem hH₂_hom hH₂_no3 hH₂_mon H₃D hH₃_mem hH₃_hom hH₃_no2 hH₃_mon

private theorem regDvrLiftBundle_proof : RegDvrLiftBundle where
  exists_dvr_lift_etaL := @exists_dvr_lift_etaL

end RegDvrLiftProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.RegDvrLiftBundle :=
  FptGlobalOneForm.regDvrLiftBundle_proof
