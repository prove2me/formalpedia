-- Prove2me | Theorems.hex_13.hex_6f.Thm_P2M_GlobalTheory_CartanStep_aug___df9b35717f3e
-- name    : P2M_GlobalTheory_CartanStep_aug___df9b35717f3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:24:53.409972+00:00
-- url     : https://prove2.me/theorems/136f3668-cf41-59be-b826-fe38242353ca
-- title:
--   P2 M Global Theory Cartan Step aug   df9b35717f3e: P2 M Global Theory Cartan Step aug   df9b35717f3e
-- statement:
--   The P2 M Global Theory Cartan Step aug   df9b35717f3e construction uses the P2 M Global Theory Cartan Step aug   df9b35717f3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCofaceComplexOfFunctorDZeroOne.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCofaceComplexOfFunctorDZeroOne.lean#L34-L37

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_64.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCofaceComplexOfFunctorDZeroOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanStep
variable {T : Type 1} [Category.{0} T]

theorem P2M_GlobalTheory_CartanStep_aug___df9b35717f3e {U : T} {X : CosimplicialObject T} (a : (CosimplicialObject.const T).obj U ⟶ X) (j : Fin 2) :
    a.app (SimplexCategory.mk 0) ≫ X.δ j = a.app (SimplexCategory.mk 1) := by sorry

alias «GlobalTheory».«CartanStep».«aug_δ» := P2M_GlobalTheory_CartanStep_aug___df9b35717f3e
