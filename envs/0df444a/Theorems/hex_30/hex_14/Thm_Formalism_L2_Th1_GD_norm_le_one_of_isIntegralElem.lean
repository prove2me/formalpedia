-- Prove2me | Theorems.hex_30.hex_14.Thm_Formalism_L2_Th1_GD_norm_le_one_of_isIntegralElem
-- name    : Formalism.L2.Th1.GD.norm_le_one_of_isIntegralElem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:41:22.583451+00:00
-- url     : https://prove2.me/theorems/30141c90-d5a4-4780-85b5-224a1374edf6
-- title:
--   GD: norm le one of is Integral Elem
-- statement:
--   The GD construction uses the norm le one of is Integral Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Inertia.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Inertia.lean#L33-L42

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.Th1.GD.norm_le_one_of_isIntegralElem {x : ℂ_[p]} (hx : (Int.castRingHom ℂ_[p]).IsIntegralElem x) :
    ‖x‖ ≤ 1 := by sorry
