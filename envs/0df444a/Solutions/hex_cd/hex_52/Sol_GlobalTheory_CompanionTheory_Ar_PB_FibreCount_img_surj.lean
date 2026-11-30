-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibreCount.img_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:20.978347+00:00
-- url     : https://prove2.me/submissions/7f425f98-d2e9-41cb-81fb-f6c8056eb394

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Theorems.hex_61.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_basePart_orbit
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_comp_orbit
import Theorems.hex_e6.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_mCoordIdeal_eq_of_orbit
import Theorems.hex_2c.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_chart_ne
import Theorems.hex_2e.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_exists_normal
import Theorems.hex_b1.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_exists_normal_base
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_eq_of_orbit_normal
import Theorems.hex_13.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_sameOrbit_of_blocks
import Theorems.hex_16.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_trans_unit
import Theorems.hex_0c.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_exists_point
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_refl
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_symm
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_c8.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_IsImg_orbit
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_c3.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_comp_orbit
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ba.hex_45.Thm_GlobalTheory_T_flag_cover_arithmetic_first
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
import Theorems.hex_5d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_CoordinateConeArithVar_isMultiHomogIdeal_e52032a6c383
import Theorems.hex_21.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_Geo_mem_mcPts_of_sameOrbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibreCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.FibreCount
theorem _root_.solution {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} (Cv : FlagCover M' M) {d : ℕ}
    (hy : IsArithVar (mCoordIdeal y) (d + 2)) (hy' : IsArithVar (mCoordIdeal y') (d + 2))
    {w : (Σ k, ι k) → ℂ} (hw : w ∈ mcPts (mCoordIdeal y)) {b' : (Σ k, baseIdx ι' M'.blk k) → ℂ}
    (hb' : b' ∈ mcPts (mCoordIdeal M'.x)) (ho : SameOrbit (fun p => b' (Cv.v p)) (basePart M.blk w)) :
    ∃ z, z ∈ mcPts (mCoordIdeal y') ∧ SameOrbit (basePart M'.blk z) b' ∧ CovMap.IsImg Cv z w := by
  have P := GlobalTheory.T.flag_model_base_projection_points K ι Φ y Ψ N j M
  have P' := GlobalTheory.T.flag_model_base_projection_points K' ι' Φ' y' Ψ N j M'
  obtain ⟨F', hF', hg'0⟩ := P'.2.1 b' hb'
  obtain ⟨b, ob, nb⟩ := exists_normal F'.c b' fun k => chart_ne (hg'0.1 k)
  have hbm := mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) ob hb'
  have hg' : M'.GoodAt F' (mCoordIdeal b) := by rw [mCoordIdeal_eq_of_orbit ob]; exact hg'0
  have ov : SameOrbit (b ∘ Cv.v) (basePart M.blk w) := Cj.sameOrbit_trans (comp_orbit Cv.block ob) ho
  have hbv := mem_mcPts_of_sameOrbit (CoordinateConeArithVar.isMultiHomogIdeal _) ov (P.1 w hw)
  obtain ⟨F, hF, hg⟩ := P.2.1 _ hbv
  have hgw : M.GoodAt F (mCoordIdeal (basePart M.blk w)) := by rw [← mCoordIdeal_eq_of_orbit ov]; exact hg
  obtain ⟨w₁, ow, nw⟩ := exists_normal_base M.blk F.c w fun k => chart_ne (hgw.1 k)
  have hw₁ := mem_mcPts_of_sameOrbit hy.2.1.2.1 ow hw
  have obw := basePart_orbit M.blk ow
  have hgw₁ : M.GoodAt F (mCoordIdeal (basePart M.blk w₁)) := by rw [mCoordIdeal_eq_of_orbit obw]; exact hgw
  obtain ⟨g, fl⟩ := (P.2.2 F hF w₁ (P.1 w₁ hw₁) hgw₁ nw).1 hw₁
  have hT := trans_unit Cv hbm hF' hF hg' hg
  have hTg : (fun τ => Cv.trans F' F b τ * ((Cv.trans F' F b τ)⁻¹ * g τ)) = g := funext fun τ =>
    Matrix.mul_nonsing_inv_cancel_left _ _ (hT τ).2.isUnit
  have hh : ∀ τ, IsBlockDiag j ((Cv.trans F' F b τ)⁻¹ * g τ) ∧ ((Cv.trans F' F b τ)⁻¹ * g τ).det ≠ 0 := fun τ =>
    ⟨((hT τ).1.inv (hT τ).2.isUnit).mul (fl.2.1 τ).1, by
      have hi : IsUnit (Cv.trans F' F b τ)⁻¹.det := by
        rw [Matrix.det_nonsing_inv]
        exact ((hT τ).2.isUnit).ringInverse
      rw [Matrix.det_mul]
      exact mul_ne_zero hi.ne_zero (fl.2.1 τ).2⟩
  obtain ⟨z, ez, flz⟩ := exists_point M' nb hh
  have hz : z ∈ mcPts (mCoordIdeal y') := (P'.2.2 F' hF' z (by rw [ez]; exact hbm) (by rw [ez]; exact hg')
    (fun k => by rw [ez]; exact nb k)).2 ⟨_, flz⟩
  obtain ⟨V, f, -, hzV, -, hf⟩ := GlobalTheory.T.flag_cover_arithmetic_first K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' z hz
  obtain ⟨-, hi⟩ := hf z ⟨hzV, hz⟩
  obtain ⟨z₀, s, t, f₀⟩ := hi z (Cj.sameOrbit_refl z) F' F hF' hF (by rw [ez]; exact hg') (by rw [ez]; exact hg) _ flz
  rw [ez] at t f₀
  rw [hTg] at f₀
  have eβ : basePart M.blk z₀ = basePart M.blk w₁ :=
    eq_of_orbit_normal (c := F.c) (Cj.sameOrbit_trans t (Cj.sameOrbit_trans ov (Cj.sameOrbit_symm obw))) f₀.1 nw
  have o₀ : SameOrbit z₀ w₁ := sameOrbit_of_blocks M.blk eβ fun p k hp => by
    obtain ⟨a, ha, va⟩ := f₀.2.2 p k hp
    obtain ⟨a', ha', va'⟩ := fl.2.2 p k hp
    refine ⟨a / a', div_ne_zero ha ha', fun m => ?_⟩
    rw [va m, va' m, eβ]
    field_simp
  refine ⟨z, hz, by rw [ez]; exact ob, hi.orbit (Cj.sameOrbit_refl z) ?_⟩
  exact Cj.sameOrbit_trans (Cj.sameOrbit_symm ow) (Cj.sameOrbit_trans (Cj.sameOrbit_symm o₀) s)
end GlobalTheory.CompanionTheory.Ar.PB.FibreCount
