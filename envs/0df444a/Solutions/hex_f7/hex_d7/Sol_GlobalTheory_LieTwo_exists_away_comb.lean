-- Prove2me | solution 1 for GlobalTheory.LieTwo.exists_away_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:57:06.012964+00:00
-- url     : https://prove2.me/submissions/3c3dbdea-4784-496d-864e-374b5519b8c7

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_c8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieFreeNearTwoPrimes
import Theorems.hex_f8.hex_d7.Thm_GlobalTheory_LieTwo_tanExp_add
import Theorems.hex_37.hex_dd.Thm_GlobalTheory_LieTwo_isLieBasisOver_of_det
import Theorems.hex_8b.hex_f2.Thm_GlobalTheory_LieTwo_isLieBasisOver_of_expBij
import Theorems.hex_2a.hex_74.Thm_GlobalTheory_LieTwo_expBij_of_isLieBasisOver
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_09.hex_28.Thm_GlobalTheory_LieComb_tanExp_single
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_f8.hex_9a.Thm_GlobalTheory_SqZero_isAway_awayHom
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_c2.hex_0a.Thm_GlobalTheory_SqZero_res_res
import Theorems.hex_ba.hex_12.Thm_GlobalTheory_SqZero_res_scl
import Theorems.hex_55.hex_ab.Thm_GlobalTheory_SqZero_res_tanExp
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_SqZero_scl_tanExp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_c4.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_one
import Theorems.hex_0c.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_pullR
import Theorems.hex_40.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_spMap
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieTwo
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap spMap_comp spMap_id comp_one' isTan_iff isLieComb_iff fB pushR pullR
  pushR_inj pushR_spMap pushR_pullR pushR_one fstD)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp epsR IsTangent IsLieComb IsLieBasis)
open TrivSqZeroExt (inl inr)
open GlobalTheory.SqZero GlobalTheory.LieBaseChange
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {n : ℕ} {S T : Type} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  {v w u : Fin n → (epsR R ⟶ G)}
variable [Smooth G.hom]
namespace GlobalTheory.LieTwo
theorem _root_.solution (hw : ∀ i, IsTangent (w i)) (hu : ∀ i, IsTangent (u i)) {a b : R}
    (p : PrimeSpectrum R) (ha : a ∉ p.asIdeal) (hb : b ∈ p.asIdeal)
    (h : IsLieBasisOver (Localization.Away a) w)
    (hv : ∀ i, v i = scl (R := R) a (w i) * scl (R := R) b (u i)) :
    ∃ c ∉ p.asIdeal, IsLieBasisOver (Localization.Away c) v := by
  have hρ := isAway_awayHom (R := R) a
  choose M hM using fun i => h.2 (res (Algebra.ofId R (Localization.Away a)) (u i))
    (IsTanOver.res ((isTan_iff _).2 (hu i)) _)
  let A : Matrix (Fin n) (Fin n) (Localization.Away a) :=
    algebraMap R (Localization.Away a) a • (1 : Matrix (Fin n) (Fin n) (Localization.Away a)) +
      algebraMap R (Localization.Away a) b • Matrix.of M
  have hA : ∀ i, res (Algebra.ofId R (Localization.Away a)) (v i) = tanExp w (A i) := by
    intro i
    have e₁ : res (Algebra.ofId R (Localization.Away a)) (w i) = tanExp w (Pi.single i 1) := by
      conv_lhs => rw [← LieComb.tanExp_single hw i, res_tanExp]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hv, res, MonObj.comp_mul]
    change res (Algebra.ofId R (Localization.Away a)) (scl (R := R) (S := R) (G := G) a (w i)) *
      res (Algebra.ofId R (Localization.Away a)) (scl (R := R) (S := R) (G := G) b (u i)) =
        tanExp w (A i)
    rw [res_scl, res_scl, e₁, hM, scl_tanExp, scl_tanExp, ← tanExp_add hw]
    congr 1
    funext j
    simp [-algebraMap_smul, A, Matrix.one_apply, Pi.single_apply, mul_comm, eq_comm]
  obtain ⟨N, d, hd⟩ := hρ.surj A.det
  have hdp : d ∉ p.asIdeal := by
    have ha' : algebraMap R p.asIdeal.ResidueField a ≠ 0 := by
      rwa [Ne, Ideal.algebraMap_residueField_eq_zero]
    have hb' : algebraMap R p.asIdeal.ResidueField b = 0 := by
      rwa [Ideal.algebraMap_residueField_eq_zero]
    obtain ⟨φ, -⟩ := hρ.lift (Algebra.ofId R p.asIdeal.ResidueField) ha'.isUnit
    have e₁ : φ.mapMatrix A = algebraMap R p.asIdeal.ResidueField a • 1 := by
      ext i j
      by_cases hij : i = j <;> simp [-algebraMap_smul, A, hb', Matrix.one_apply, hij]
    have e₂ := congrArg φ hd
    rw [map_mul, AlgHom.map_det, e₁, Matrix.det_smul, Matrix.det_one, mul_one, map_pow] at e₂
    simp only [IsScalarTower.coe_toAlgHom', AlgHom.commutes] at e₂
    rw [← Ideal.algebraMap_residueField_eq_zero, ← e₂]
    exact mul_ne_zero (pow_ne_zero _ ha') (pow_ne_zero _ ha')
  refine ⟨a * d, fun hc => (p.isPrime.mem_or_mem hc).elim ha hdp, ?_⟩
  have hc := (isAway_awayHom (R := R) (a * d)).unit
  rw [map_mul] at hc
  obtain ⟨α, -⟩ := hρ.lift (awayHom R (a * d)) (isUnit_of_mul_isUnit_left hc)
  refine isLieBasisOver_of_det hw (isLieBasisOver_of_expBij
    (expBij_of_isLieBasisOver hw h ((inlS R _).comp α))) (M := α.mapMatrix A) (fun i => ?_) ?_
  · rw [Subsingleton.elim (Algebra.ofId R (Localization.Away (a * d)))
      (α.comp (Algebra.ofId R (Localization.Away a))), ← res_res, hA, res_tanExp]
    rfl
  · rw [← AlgHom.map_det]
    have e₂ := congrArg α hd
    rw [map_mul] at e₂
    refine isUnit_of_mul_isUnit_left (y := α (awayHom R a a ^ N)) ?_
    rw [e₂]
    simpa only [IsScalarTower.coe_toAlgHom', AlgHom.commutes] using isUnit_of_mul_isUnit_right hc
end GlobalTheory.LieTwo
