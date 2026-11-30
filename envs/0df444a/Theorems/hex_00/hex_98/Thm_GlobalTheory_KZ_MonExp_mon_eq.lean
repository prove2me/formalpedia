-- Prove2me | Theorems.hex_00.hex_98.Thm_GlobalTheory_KZ_MonExp_mon_eq
-- name    : GlobalTheory.KZ.MonExp.mon_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:39:59.895159+00:00
-- url     : https://prove2.me/theorems/0098015b-06d9-43f0-9e44-6bf260f3e787
-- title:
--   Mon Exp: mon eq
-- statement:
--   The Mon Exp construction uses the mon eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L24-L26

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MonExp

theorem GlobalTheory.KZ.MonExp.mon_eq (R : Type) [CommRing R] (w : ℕ) (i : Fin (w + 1)) :
    mon R w i = MvPolynomial.monomial (ex w i) 1 := by sorry
