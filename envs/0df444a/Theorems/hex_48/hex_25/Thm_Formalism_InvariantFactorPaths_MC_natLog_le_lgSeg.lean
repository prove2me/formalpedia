-- Prove2me | Theorems.hex_48.hex_25.Thm_Formalism_InvariantFactorPaths_MC_natLog_le_lgSeg
-- name    : Formalism.InvariantFactorPaths.MC.natLog_le_lgSeg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:24.708504+00:00
-- url     : https://prove2.me/theorems/4825d6e5-992e-41ae-9fb5-999fe2c3ac95
-- title:
--   MC: nat Log le lg Seg
-- statement:
--   The MC construction uses the nat Log le lg Seg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/PartnerMeanCoordinates/PartnerMeanProofs/GramHypothesisOfLogBound.lean#L27-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/PartnerMeanCoordinates/PartnerMeanProofs/GramHypothesisOfLogBound.lean#L27-L46

import Definitions.hex_2b.hex_fc.Def_Formalism_PolynomialDimension_ChainOrderLetters
import Definitions.hex_e4.hex_6d.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMCKap7
import Definitions.hex_9c.hex_90.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_NatLogLeOfLe
import Definitions.hex_58.hex_17.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GammaZeroIntegral
import Definitions.hex_d5.hex_ee.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_TheoremMXBOfPoint
import Definitions.hex_ab.hex_c4.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_PartnerMeanProofs_GramHypothesisOfLogBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.MC
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.L4 MvPolynomial Finset

theorem Formalism.InvariantFactorPaths.MC.natLog_le_lgSeg (p : ℕ) [Fact p.Prime] (a : ℝ) (r x : ℕ) (ha : 0 ≤ a) (hr : 1 ≤ r)
    (hx : (x : ℝ) ≤ p * (8 * a + r)) : (Nat.log p x : ℝ) ≤ lgSeg p a r := by sorry
