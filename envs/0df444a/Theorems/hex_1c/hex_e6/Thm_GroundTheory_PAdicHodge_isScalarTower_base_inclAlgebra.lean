-- Prove2me | Theorems.hex_1c.hex_e6.Thm_GroundTheory_PAdicHodge_isScalarTower_base_inclAlgebra
-- name    : GroundTheory.PAdicHodge.isScalarTower_base_inclAlgebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:09.326145+00:00
-- url     : https://prove2.me/theorems/1ce6eeb4-4595-5455-9c68-4819ccdc3850
-- title:
--   PAdic Hodge: is Scalar Tower base incl Algebra
-- statement:
--   The PAdic Hodge construction uses the is Scalar Tower base incl Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FieldOfNormsDef.lean#L54-L57

import Mathlib
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] {Ω : Type*} [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}

theorem GroundTheory.PAdicHodge.isScalarTower_base_inclAlgebra {E E' : IntermediateField K Ω} (h : E ≤ E') :
    @IsScalarTower K E E' _ (inclAlgebra h).toSMul _ := by sorry
