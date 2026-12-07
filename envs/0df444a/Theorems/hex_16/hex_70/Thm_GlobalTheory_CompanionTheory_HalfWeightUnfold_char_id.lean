-- Prove2me | Theorems.hex_16.hex_70.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_char_id
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.char_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:57.069726+00:00
-- url     : https://prove2.me/theorems/1670551e-f2c6-5a11-94e4-c6f8ee345610
-- title:
--   Half Weight Unfold: char id
-- statement:
--   The Half Weight Unfold construction uses the char id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L103-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L103-L120

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightUnfold

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.char_id {N M : ℕ} [NeZero N] [NeZero M] (hM : N ∣ M) (χ : DirichletCharacter ℂ N)
    (c : DirichletCharacter ℂ M) (d : ℕ) (hu : IsUnit (d : ZMod M)) :
    χ (d : ZMod N) * conj ((c * DirichletCharacter.changeLevel hM χ⁻¹)⁻¹ (d : ZMod M)) =
      c (d : ZMod M) := by sorry
