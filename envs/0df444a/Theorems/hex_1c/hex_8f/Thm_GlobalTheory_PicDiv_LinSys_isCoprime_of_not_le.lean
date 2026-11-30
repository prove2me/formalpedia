-- Prove2me | Theorems.hex_1c.hex_8f.Thm_GlobalTheory_PicDiv_LinSys_isCoprime_of_not_le
-- name    : GlobalTheory.PicDiv.LinSys.isCoprime_of_not_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:23:49.044699+00:00
-- url     : https://prove2.me/theorems/1c8f557b-4fb6-431b-891f-5d9cb58478ab
-- title:
--   Lin Sys: is Coprime of not le
-- statement:
--   The Lin Sys construction uses the is Coprime of not le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalBoundedIn.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalBoundedIn.lean#L60-L64

import Mathlib
import Definitions.hex_47.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombination
import Definitions.hex_61.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapNormMemSpan
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLowDegreeCoordsModMul
import Definitions.hex_1e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegLtTwoCorrectionSimple
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PicDiv GlobalTheory.PicDiv.LinSys

theorem GlobalTheory.PicDiv.LinSys.isCoprime_of_not_le {A : Type} [CommRing A] {M D : Ideal A} (hM : M.IsMaximal)
    (h : ¬ D ≤ M) : IsCoprime M D := by sorry
