-- Prove2me | solution 1 for CompanionTheory.WaveGrid.WAt.kfin_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:33:57.113497+00:00
-- url     : https://prove2.me/submissions/ced67a3a-a85e-47df-a8fe-92c0f90c52e2

import Definitions.hex_79.hex_f2.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_SpanBall
import Definitions.hex_45.hex_50.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_EigStrOfMem
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_c9.hex_53.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellZetaMinors
import Definitions.hex_07.hex_7d.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CoefOfOfWsp
import Theorems.hex_77.hex_95.Thm_CompanionTheory_LimBd_Main_gap_of_box
import Theorems.hex_ef.hex_f5.Thm_CompanionTheory_LimBd_Main_wsp_orth
import Theorems.hex_c9.hex_1c.Thm_CompanionTheory_WaveGrid_MomL_ew_sum_le
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WAt
open MeasureTheory Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.QuantumDeterminants CompanionTheory.WaveGrid CompanionTheory.WaveGrid.SpanBall
open CompanionTheory.WaveGrid.MomL (mnr momL ew_sum_le)
open CompanionTheory.LimBd.Main (ZuckT ZuckDualT KDecay Wsp Letters IsCoef wsp_orth gap_of_box CoefCC CoefEig PhZero BetaInfZero)
open scoped InnerProductSpace ENNReal
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace CompanionTheory.WaveGrid.WAt
theorem _root_.solution {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] {σ : B.Mat k r → (H →L[ℂ] H)} {σ' : B.Mat k r → (H' →L[ℂ] H')} (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ g ∈ UH (Hpk k r), ∀ x, U (σ g x) = σ' g (U x)) {v : H} (hv : PI.UpqRep.IsKFinHpk (k := k) (r := r) σ v) :
    PI.UpqRep.IsKFinHpk (k := k) (r := r) σ' (U v) := by
  obtain ⟨S, hS, hvS, hst⟩ := hv
  refine ⟨S.map U.toLinearEquiv.toLinearMap, inferInstance, Submodule.mem_map_of_mem hvS, ?_⟩
  rintro g hg _ ⟨x, hx, rfl⟩
  exact ⟨σ g x, hst g hg x hx, hU g hg.1 x⟩
end CompanionTheory.WaveGrid.WAt
