-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibreCount.fibre_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:42:46.777632+00:00
-- url     : https://prove2.me/submissions/9c5e166e-c966-49a0-b18d-d47f4b044b0a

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
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_orbit_eq_iff
import Theorems.hex_a0.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_img_inj
import Theorems.hex_cd.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_img_surj
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_symm
import Theorems.hex_bb.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_sameOrbit_trans
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_eb.hex_cb.Thm_GlobalTheory_T_flag_cover_arithmetic_third
import Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points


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
namespace GlobalTheory.CompanionTheory.Ar.PB.FibreCount
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (Φ' : Type) [Field Φ'] (y' : (Σ k, ι' k) → Φ') (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M) (d : ℕ), IsArithVar (mCoordIdeal y) (d + 2) → IsArithVar (mCoordIdeal y') (d + 2) → ∀ w ∈ mcPts (mCoordIdeal y), {O | ∃ z ∈ mcPts (mCoordIdeal y'), O = {z'' | SameOrbit z'' z} ∧ CovMap.IsImg Cv z w}.ncard = (GroundTheory.Heights₂.Heights.Inter.ptsOverPt (mCoordIdeal M'.x) Cv.v (basePart M.blk w)).ncard := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K' _ ι' _ Φ' _ y' M' Cv d hy hy' w hw
  have P' := GlobalTheory.T.flag_model_base_projection_points K' ι' Φ' y' Ψ N j M'
  have hS : ∀ O : Set ((Σ k, ι' k) → ℂ), (∃ z ∈ mcPts (mCoordIdeal y'), O = {z'' | SameOrbit z'' z} ∧ CovMap.IsImg Cv z w) →
      ∃ z, z ∈ mcPts (mCoordIdeal y') ∧ O = {z'' | SameOrbit z'' z} ∧ CovMap.IsImg Cv z w :=
    fun O ⟨z, a, b, c⟩ => ⟨z, a, b, c⟩
  choose! g hg using hS
  refine Set.ncard_congr (fun O _ => {b | SameOrbit b (basePart M'.blk (g O))}) ?_ ?_ ?_
  · intro O hO
    obtain ⟨hz, -, hi⟩ := hg O hO
    exact ⟨_, P'.1 _ hz, rfl, Cj.sameOrbit_symm (GlobalTheory.T.flag_cover_arithmetic_third K ι Φ y Ψ N j M K' ι' Φ' y' M' Cv d hy hy' _ hz w hi)⟩
  · intro O O' hO hO' e
    obtain ⟨hz, e₁, hi⟩ := hg O hO
    obtain ⟨hz', e₂, hi'⟩ := hg O' hO'
    exact e₁.trans ((orbit_eq_iff.2 (img_inj Cv hy hy' hw hz hz' hi hi' (orbit_eq_iff.1 e))).trans e₂.symm)
  · rintro O' ⟨b', hb', rfl, ho⟩
    obtain ⟨z, hz, ob, hi⟩ := img_surj Cv hy hy' hw hb' ho
    have hO : ∃ z₀ ∈ mcPts (mCoordIdeal y'), {z'' | SameOrbit z'' z} = {z'' | SameOrbit z'' z₀} ∧ CovMap.IsImg Cv z₀ w :=
      ⟨z, hz, rfl, hi⟩
    refine ⟨_, hO, ?_⟩
    obtain ⟨-, e, -⟩ := hg _ hO
    exact orbit_eq_iff.2 (Cj.sameOrbit_trans (basePart_orbit _ (Cj.sameOrbit_symm (orbit_eq_iff.1 e))) ob)
end GlobalTheory.CompanionTheory.Ar.PB.FibreCount
