-- Prove2me | Theorems.hex_38.hex_4b.Thm_GlobalTheory_submodule_relIndex_split
-- name    : GlobalTheory.submodule_relIndex_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:46.283078+00:00
-- url     : https://prove2.me/theorems/384bbb8c-8a8c-5d5e-8fba-35ced7830ae3
-- title:
--   Global Theory: submodule rel Index split
-- statement:
--   The Global Theory construction uses the submodule rel Index split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexMapMulRelIndexKer.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexMapMulRelIndexKer.lean#L37-L49

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_6a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapMulRelIndexKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory

theorem GlobalTheory.submodule_relIndex_split {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (A B : Submodule R M) (hAB : A ≤ B) :
    A.toAddSubgroup.relIndex B.toAddSubgroup =
      (A.map f).toAddSubgroup.relIndex (B.map f).toAddSubgroup *
        (A ⊓ LinearMap.ker f).toAddSubgroup.relIndex (B ⊓ LinearMap.ker f).toAddSubgroup := by sorry
