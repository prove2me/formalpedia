-- Prove2me | Theorems.hex_2c.hex_41.Thm_UnitaryThetaMoves_norm_units_zpow
-- name    : UnitaryThetaMoves.norm_units_zpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:11:12.315054+00:00
-- url     : https://prove2.me/theorems/2c41b016-a047-5269-8513-bbbda6085d54
-- title:
--   Unitary Theta Moves: norm units zpow
-- statement:
--   The Unitary Theta Moves construction uses the norm units zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L15-L16

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]

theorem UnitaryThetaMoves.norm_units_zpow (x : Cˣ) (z : ℤ) : ‖((x ^ z : Cˣ) : C)‖ = ‖(x : C)‖ ^ z := by sorry
