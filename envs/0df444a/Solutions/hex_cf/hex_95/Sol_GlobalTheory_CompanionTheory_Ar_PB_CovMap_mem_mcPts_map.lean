-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovMap.mem_mcPts_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:49:55.81425+00:00
-- url     : https://prove2.me/submissions/4d11be53-6bdf-41d5-941c-1d3ee541eb74

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_f5.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionMapLocallyAnalyticStatement
import Definitions.hex_31.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCompatiblePullbackStatement
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFourthStatement
import Definitions.hex_3b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifthStatement
import Definitions.hex_85.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSixthStatement
import Definitions.hex_ae.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventhStatement
import Definitions.hex_6c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighthStatement
import Definitions.hex_91.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinthStatement
import Definitions.hex_8d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsMultiHomogIdealMap
import Theorems.hex_a9.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_eval_map_rename
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_6c.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockGenFinite_eval_map_rename_ac7a7340c815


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.CovMap
theorem _root_.solution {v : (Σ k, ι k) → (Σ k, ι' k)} {J : Ideal (MRing ι)} {zt : (Σ k, ι' k) → ℂ}
    (h0 : ∀ k, ∃ i, zt ⟨k, i⟩ ≠ 0) (hz : ∀ f ∈ J, eval (fun p => zt (v p)) (map (Int.castRingHom ℂ) f) = 0) :
    zt ∈ mcPts (J.map (rename v : MRing ι →ₐ[ℤ] MRing ι').toRingHom) := by
  refine ⟨h0, ?_⟩
  have hle : J.map (rename v : MRing ι →ₐ[ℤ] MRing ι').toRingHom ≤
      RingHom.ker ((eval zt).comp (map (Int.castRingHom ℂ)) : MRing ι' →+* ℂ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change eval zt (map (Int.castRingHom ℂ) (rename v s : MRing ι')) = 0
    rw [eval_map_rename]
    exact hz s hs
  intro f hf
  exact RingHom.mem_ker.mp (hle hf)
end GlobalTheory.CompanionTheory.Ar.PB.CovMap
