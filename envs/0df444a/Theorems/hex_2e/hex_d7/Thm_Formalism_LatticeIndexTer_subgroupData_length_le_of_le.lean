-- Prove2me | Theorems.hex_2e.hex_d7.Thm_Formalism_LatticeIndexTer_subgroupData_length_le_of_le
-- name    : Formalism.LatticeIndexTer.subgroupData.length_le_of_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T18:21:55.433406+00:00
-- url     : https://prove2.me/theorems/2ed79c34-6852-483b-82b9-7553e62d0845
-- title:
--   subgroup Data: length le of le
-- statement:
--   The subgroup Data construction uses the length le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogFactorialIndices/SignedSubspaceIndex/SubspaceLatticeIndex.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LogFactorialIndices/SignedSubspaceIndex/SubspaceLatticeIndex.lean#L18-L33

import Definitions.hex_42.hex_4d.Def_Formalism_LogFactorialIndices_StatementIdx
import Definitions.hex_ea.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ChainLength
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPowSmulMem
import Definitions.hex_08.hex_6b.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_SubspaceLatticeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
noncomputable section
open Formalism Formalism.LatticeIndexTer Formalism.LatticeIndexTer.subgroupData
variable {O X : Type} [CommRing O] [AddCommGroup X] [Module O X]

theorem Formalism.LatticeIndexTer.subgroupData.length_le_of_le {S T A B : Submodule O X} (hST : S ≤ T) (hBA : B ≤ A)
    (hSA : S ⊓ A ≤ B) :
    Module.length O (S ⧸ B.comap S.subtype) ≤ Module.length O (T ⧸ A.comap T.subtype) := by sorry
