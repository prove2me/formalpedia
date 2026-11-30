-- Prove2me | Theorems.hex_24.hex_c6.Thm_GlobalTheory_KZ_MonExp_map_mon
-- name    : GlobalTheory.KZ.MonExp.map_mon
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:40:45.8419+00:00
-- url     : https://prove2.me/theorems/24c67c27-c20e-5f70-a297-41a41d806afb
-- title:
--   Mon Exp: map mon
-- statement:
--   The Mon Exp construction uses the map mon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BinaryMonomialDegreeSubstExpansion.lean#L93-L95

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

theorem GlobalTheory.KZ.MonExp.map_mon (R : Type) [CommRing R] (w : ℕ) (i : Fin (w + 1)) :
    MvPolynomial.map (Int.castRingHom R) (mon ℤ w i) = mon R w i := by sorry
