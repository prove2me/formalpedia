-- Prove2me | Theorems.hex_47.hex_32.Thm_GlobalTheory_T_permutation_at_small_place
-- name    : GlobalTheory.T.permutation_at_small_place
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:39:44.354426+00:00
-- url     : https://prove2.me/theorems/473229d9-ae03-57e4-9d45-681dcd9b9bbb
-- title:
--   T: permutation at small place
-- statement:
--   The T construction uses the permutation at small place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PermutationAtSmallPlaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PermutationAtSmallPlaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d9.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermutationAtSmallPlace
import Definitions.hex_d5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassesAt
import Definitions.hex_06.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermutationAtSmallPlaceStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.permutation_at_small_place : InRange fun _ _ _ _ p j P _ w => SmallAt p j P w → PermAt p j P w := by sorry
