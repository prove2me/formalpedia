-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.cfg_aeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:21.218157+00:00
-- url     : https://prove2.me/submissions/9eccbcc4-7b8d-4870-a2f3-40248e7ba62e

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {τ : D.what₂.Tau} (ok : (cfgOf D τ).Ok) : 0 < (cfgOf D τ).aeff := by
  generalize cfgOf D τ = c at ok ⊢
  have hk : (4 : ℝ) ≤ c.k := by exact_mod_cast ok.hk
  have hD := ok.hDel
  have hv0 := ok.hv0
  have hv1 : 0 ≤ c.v 1 := by
    unfold Sz.Cfg.v
    push_cast
    nlinarith
  have ha := ok.ha
  unfold Sz.Cfg.aeff
  split_ifs with ht
  · obtain ⟨hbp, -⟩ := ok.htop ht
    have hb1 := ok.hb1
    exact div_pos (mul_pos (by nlinarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  · nlinarith
end Formalism.MainNotions.BridgeLemma
