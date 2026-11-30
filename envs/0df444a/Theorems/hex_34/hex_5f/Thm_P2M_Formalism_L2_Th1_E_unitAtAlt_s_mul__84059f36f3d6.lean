-- Prove2me | Theorems.hex_34.hex_5f.Thm_P2M_Formalism_L2_Th1_E_unitAtAlt_s_mul__84059f36f3d6
-- name    : P2M_Formalism_L2_Th1_E_unitAtAlt_s_mul__84059f36f3d6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:59:26.520391+00:00
-- url     : https://prove2.me/theorems/345f28fe-3fe9-5b07-8e5c-2fa9ba64565b
-- title:
--   P2 M Formalism L2 Th1 E unit At Alt s mul  84059f36f3d6: P2 M Formalism L2 Th1 E unit At Alt s mul  84059f36f3d6
-- statement:
--   The P2 M Formalism L2 Th1 E unit At Alt s mul  84059f36f3d6 construction uses the P2 M Formalism L2 Th1 E unit At Alt s mul  84059f36f3d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L64-L68

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.unitAtAlt
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem P2M_Formalism_L2_Th1_E_unitAtAlt_s_mul__84059f36f3d6 {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by sorry

alias «Formalism».«L2».«Th1».«E».«unitAtAlt».«s_mul'» := P2M_Formalism_L2_Th1_E_unitAtAlt_s_mul__84059f36f3d6
