-- Prove2me | Theorems.hex_1e.hex_d6.Thm_CompanionTheory_WaveGrid_WGlue_wLoc1N_of
-- name    : CompanionTheory.WaveGrid.WGlue.wLoc1N_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:21:11.62524+00:00
-- url     : https://prove2.me/theorems/1ed64147-b96a-5f49-ab08-8da2b0e94d56
-- title:
--   WGlue: w Loc1 N of
-- statement:
--   The WGlue construction uses the w Loc1 N of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedUniformRotatedOfExpansion.lean#L30-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/WeightedUniformRotatedOfExpansion.lean#L30-L159

import Definitions.hex_40.hex_d9.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_TiedNum
import Definitions.hex_8c.hex_92.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NormalizedMeasureScaling
import Definitions.hex_25.hex_d7.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PowFourLeRpowNineHalves
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Definitions.hex_e6.hex_e1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RatioInvLeFrameFactor
import Definitions.hex_d6.hex_07.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedUniformRotatedOfExpansion
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.WGlue
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.TheoremBConstants
  Formalism.MainNotions.BigCellDensity Formalism.L2.SG.Pf.BesselExpansion
open CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Tied
open scoped ENNReal
set_option maxHeartbeats 1600000

theorem CompanionTheory.WaveGrid.WGlue.wLoc1N_of (hW : ∀ Cb, WEnd.WBp Cb) {Cgc : ℝ} (hCC : CoefCC1 Cgc) (Ch Ca : ℝ) :
    ∃ C Cg₀ : ℝ, 0 ≤ C ∧ ∀ Cg, Cg₀ ≤ Cg → ∀ D : D7,
      WLoc1 D Ch Cg Ca C fun L => L.μN = Formalism.FourierDecayAlt.D.muN D.R.k D.R.rS := by sorry
