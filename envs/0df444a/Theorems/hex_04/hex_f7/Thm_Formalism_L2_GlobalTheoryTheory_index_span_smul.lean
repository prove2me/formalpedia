-- Prove2me | Theorems.hex_04.hex_f7.Thm_Formalism_L2_GlobalTheoryTheory_index_span_smul
-- name    : Formalism.L2.GlobalTheoryTheory.index_span_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:07:09.188574+00:00
-- url     : https://prove2.me/theorems/04f7f5c2-7463-53cb-8091-9636c4c49538
-- title:
--   Global Theory Theory: index span smul
-- statement:
--   The Global Theory Theory construction uses the index span smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesOm.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/LinkTiesOm.lean#L13-L40

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory NumberField
variable {M : Type*} [Field M] [NumberField M]

theorem Formalism.L2.GlobalTheoryTheory.index_span_smul (d : M) (hd : d ≠ 0) (a : 𝓞 M) :
    ((Submodule.span (𝓞 M) {a • d}).toAddSubgroup.addSubgroupOf
      (Submodule.span (𝓞 M) {d}).toAddSubgroup).index = (Algebra.norm ℤ a).natAbs := by sorry
