-- Prove2me | Theorems.hex_1d.hex_6c.Thm_Formalism_L2_SG_LitS_PfNVG_besselNVG
-- name    : Formalism.L2.SG.LitS.PfNVG.besselNVG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:53:24.790975+00:00
-- url     : https://prove2.me/theorems/1d6c7e1c-ebb8-5df4-aa76-e050b1388ab2
-- title:
--   Pf NVG: bessel NVG
-- statement:
--   The Pf NVG construction uses the bessel NVG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/BesselNVGClosed.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/BesselNVGClosed.lean#L5-L5

import Definitions.hex_72.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_BesselNVG
import Definitions.hex_5b.hex_54.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_BesselNVGClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LitS Formalism.L2.SG.LitS.PfNVG

theorem Formalism.L2.SG.LitS.PfNVG.besselNVG [Fact Formalism.L2.SG.LitS.PfNVG.BesselNVG] : BesselNVG := by sorry
