-- Prove2me | solution 1 for Formalism.L2.S.Pv.Mom.gapOK_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:04:32.774069+00:00
-- url     : https://prove2.me/submissions/56b8974d-553d-49f1-9154-12f3b6cad07f

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution {k r : ℕ} {h0 h : ℝ} (h1 : Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h0) (hle : h0 ≤ h) :
    Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h := by
  obtain ⟨hk, h2, h3, h4⟩ := h1
  have hmono : Formalism.FourierDecayAlt.ThreeDimData.aOf r h0 ≤ Formalism.FourierDecayAlt.ThreeDimData.aOf r h := by
    unfold Formalism.FourierDecayAlt.ThreeDimData.aOf
    apply div_le_div_of_nonneg_right hle
    positivity
  exact ⟨hk, h2.trans hle, h3.trans hmono, h4.trans hmono⟩
end Formalism.L2.S.Pv.Mom
