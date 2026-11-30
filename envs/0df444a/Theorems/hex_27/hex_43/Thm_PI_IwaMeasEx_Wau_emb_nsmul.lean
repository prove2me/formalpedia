-- Prove2me | Theorems.hex_27.hex_43.Thm_PI_IwaMeasEx_Wau_emb_nsmul
-- name    : PI.IwaMeasEx.Wau.emb_nsmul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:55.981599+00:00
-- url     : https://prove2.me/theorems/2743539f-f2c0-599d-9fab-b7c04eaeabc7
-- title:
--   Wau: emb nsmul
-- statement:
--   The Wau construction uses the emb nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/ExistsDenLattice.lean#L237-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/ExistsDenLattice.lean#L237-L238

import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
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
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {B : Type} [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)

theorem PI.IwaMeasEx.Wau.emb_nsmul (N : ℕ) (c : ι → B) : emb b (N • c) = N • emb b c := by sorry
