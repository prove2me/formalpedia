-- Prove2me | Theorems.hex_42.hex_00.Thm_PI_IwaMeasEx_PD_antiLev_wittJ
-- name    : PI.IwaMeasEx.PD.antiLev_wittJ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:44:15.029288+00:00
-- url     : https://prove2.me/theorems/420099f2-c235-5cc2-be59-e1b096fb6414
-- title:
--   PD: anti Lev witt J
-- statement:
--   The PD construction uses the anti Lev witt J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AntiLevWittJ.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/AntiLevWittJ.lean#L14-L22

import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
import Definitions.hex_c8.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AntiLevWittJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.PD
open Matrix NumberField Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
open scoped TensorProduct
variable {J n₀ : ℕ} (c : Composition J)

theorem PI.IwaMeasEx.PD.antiLev_wittJ {R : Type} [CommRing R] [StarRing R] (J0 : Matrix (Fin n₀) (Fin n₀) R) :
    AntiLev (levW (n₀ := n₀) c) c.length (wittJ (J := J) J0) := by sorry
