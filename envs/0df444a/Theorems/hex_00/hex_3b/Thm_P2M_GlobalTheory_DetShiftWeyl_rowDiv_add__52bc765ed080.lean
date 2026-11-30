-- Prove2me | Theorems.hex_00.hex_3b.Thm_P2M_GlobalTheory_DetShiftWeyl_rowDiv_add__52bc765ed080
-- name    : P2M_GlobalTheory_DetShiftWeyl_rowDiv_add__52bc765ed080
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:41:10.089034+00:00
-- url     : https://prove2.me/theorems/003b2d97-6b04-5668-b65d-608e3353b76e
-- title:
--   P2 M Global Theory Det Shift Weyl row Div add  52bc765ed080: P2 M Global Theory Det Shift Weyl row Div add  52bc765ed080
-- statement:
--   The P2 M Global Theory Det Shift Weyl row Div add  52bc765ed080 construction uses the P2 M Global Theory Det Shift Weyl row Div add  52bc765ed080 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetPowerProductMulMemDelWShiftIff.lean#L92-L95

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetPowerProductMulMemDelWShiftIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DetShiftWeyl
open MvPolynomial WeylLatticeDuality GlobalTheory.IntegralityCompare

theorem P2M_GlobalTheory_DetShiftWeyl_rowDiv_add__52bc765ed080 (R : Type) [CommRing R] {r n : ℕ} (a b : Fin r) (k : ℕ) (f g : MvPolynomial (Fin r × Fin n) R) :
    rowDiv R a b k (f + g) = rowDiv R a b k f + rowDiv R a b k g := by sorry

alias «GlobalTheory».«DetShiftWeyl».«rowDiv_add'» := P2M_GlobalTheory_DetShiftWeyl_rowDiv_add__52bc765ed080
