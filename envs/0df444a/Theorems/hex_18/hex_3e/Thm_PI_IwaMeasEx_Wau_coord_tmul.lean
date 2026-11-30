-- Prove2me | Theorems.hex_18.hex_3e.Thm_PI_IwaMeasEx_Wau_coord_tmul
-- name    : PI.IwaMeasEx.Wau.coord_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:39:44.482288+00:00
-- url     : https://prove2.me/theorems/183e59ef-c5f5-57c5-b8a0-801f0abdc354
-- title:
--   Wau: coord tmul
-- statement:
--   The Wau construction uses the coord tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L149-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdeleRing.lean#L149-L150

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open scoped TensorProduct
variable {F E B : Type} [Field F] [Field E] [Algebra F E] [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)

theorem PI.IwaMeasEx.Wau.coord_tmul (e : E) (a : B) : coord b (e ⊗ₜ[F] a) = fun k => b.repr e k • a := by sorry
