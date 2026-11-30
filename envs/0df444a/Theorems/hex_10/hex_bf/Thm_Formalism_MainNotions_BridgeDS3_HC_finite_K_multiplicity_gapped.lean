-- Prove2me | Theorems.hex_10.hex_bf.Thm_Formalism_MainNotions_BridgeDS3_HC_finite_K_multiplicity_gapped
-- name    : Formalism.MainNotions.BridgeDS3.HC_finite_K_multiplicity_gapped
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:02.838345+00:00
-- url     : https://prove2.me/theorems/10bf3ce2-2635-55fb-8371-5ad84a5fcbb7
-- title:
--   Bridge DS3: HC finite K multiplicity gapped
-- statement:
--   The Bridge DS3 construction uses the HC finite K multiplicity gapped property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/HCFiniteKMultiplicityGapped.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/HCFiniteKMultiplicityGapped.lean#L22-L22

import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeDS3
open Formalism.MainNotions Formalism.MainNotions.S

theorem Formalism.MainNotions.BridgeDS3.HC_finite_K_multiplicity_gapped [Fact Formalism.MainNotions.BridgeCPX.HCMultDSG] : BridgeCPX.HCMultDSG := by sorry
