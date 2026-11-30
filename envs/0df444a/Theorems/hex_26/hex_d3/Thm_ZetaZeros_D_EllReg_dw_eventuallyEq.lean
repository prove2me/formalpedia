-- Prove2me | Theorems.hex_26.hex_d3.Thm_ZetaZeros_D_EllReg_dw_eventuallyEq
-- name    : ZetaZeros.D.EllReg.dw_eventuallyEq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:13:11.266633+00:00
-- url     : https://prove2.me/theorems/26d31acf-5862-46f3-b521-431f9ff11e99
-- title:
--   Ell Reg: dw eventually Eq
-- statement:
--   The Ell Reg construction uses the dw eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/UnipotentAdelicQuotients/EllipticRegularity/PairingLocal.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/UnipotentAdelicQuotients/EllipticRegularity/PairingLocal.lean#L8-L15

import Definitions.hex_2c.hex_a8.Def_Formalism_UnipotentAdelicQuotients_EllRegCut
import Definitions.hex_31.hex_d2.Def_Formalism_UnipotentAdelicQuotients_EllipticRegularity_PairingLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ZetaZeros ZetaZeros.D ZetaZeros.D.EllReg
open MeasureTheory Metric Filter Topology
open scoped ContDiff FourierTransform ENNReal

theorem ZetaZeros.D.EllReg.dw_eventuallyEq {d : ℕ} (w : List (Fin d)) {f f' : E d → ℂ} {y : E d} (h : f =ᶠ[𝓝 y] f') :
    dw w f =ᶠ[𝓝 y] dw w f' := by sorry
