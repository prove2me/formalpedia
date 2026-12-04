-- Prove2me | solution 2 for GlobalTheory.T.relIndex_map_mul_relIndex_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:39:12.210338+00:00
-- url     : https://prove2.me/submissions/3ba45a4a-c4e8-4756-8e1c-1ae0b3dda2dd

import Mathlib
import Definitions.hex_6a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapMulRelIndexKer
import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_6d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapMulRelIndexKerStatement
import Theorems.hex_38.hex_4b.Thm_GlobalTheory_submodule_relIndex_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (A B : Submodule R M), A ≤ B → A.toAddSubgroup.relIndex B.toAddSubgroup = (A.map f).toAddSubgroup.relIndex (B.map f).toAddSubgroup * (A ⊓ LinearMap.ker f).toAddSubgroup.relIndex (B ⊓ LinearMap.ker f).toAddSubgroup := by
  first | exact @GlobalTheory.submodule_relIndex_split | exact GlobalTheory.submodule_relIndex_split | (intros; apply GlobalTheory.submodule_relIndex_split <;> assumption)
end _root_.GlobalTheory.T
