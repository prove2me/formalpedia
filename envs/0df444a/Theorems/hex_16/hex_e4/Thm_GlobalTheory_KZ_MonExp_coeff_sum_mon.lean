-- Prove2me | Theorems.hex_16.hex_e4.Thm_GlobalTheory_KZ_MonExp_coeff_sum_mon
-- name    : GlobalTheory.KZ.MonExp.coeff_sum_mon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:49.436023+00:00
-- url     : https://prove2.me/theorems/16e45542-364b-4b07-b64b-eae04b2d3ff4
-- title:
--   Mon Exp: coeff sum mon
-- statement:
--   The Mon Exp construction uses the coeff sum mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L32-L41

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

theorem GlobalTheory.KZ.MonExp.coeff_sum_mon (R : Type) [CommRing R] (w : ℕ) (c : Fin (w + 1) → R) (j : Fin (w + 1)) :
    MvPolynomial.coeff (ex w j) (∑ i, MvPolynomial.C (c i) * mon R w i) = c j := by sorry
