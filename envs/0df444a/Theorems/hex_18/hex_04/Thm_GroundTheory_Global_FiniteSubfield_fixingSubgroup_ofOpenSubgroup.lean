-- Prove2me | Theorems.hex_18.hex_04.Thm_GroundTheory_Global_FiniteSubfield_fixingSubgroup_ofOpenSubgroup
-- name    : GroundTheory.Global.FiniteSubfield.fixingSubgroup_ofOpenSubgroup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T08:04:40.951866+00:00
-- url     : https://prove2.me/theorems/1804575e-0737-58ca-bde7-983a1528796a
-- title:
--   Finite Subfield: fixing Subgroup of Open Subgroup
-- statement:
--   The Finite Subfield construction uses the fixing Subgroup of Open Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Invariants.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/Invariants.lean#L58-L60

import Mathlib
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
import Definitions.hex_a8.hex_a9.Def_GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
import Definitions.hex_21.hex_85.Def_GroundTheory_GlobalFields_IdeleClassGroup_Invariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.FiniteSubfield

theorem GroundTheory.Global.FiniteSubfield.fixingSubgroup_ofOpenSubgroup (U : OpenSubgroup (ℚ̄ ≃ₐ[ℚ] ℚ̄)) :
    (ofOpenSubgroup U).1.fixingSubgroup = U := by sorry
