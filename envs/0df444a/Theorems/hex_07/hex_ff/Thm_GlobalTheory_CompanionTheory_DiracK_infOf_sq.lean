-- Prove2me | Theorems.hex_07.hex_ff.Thm_GlobalTheory_CompanionTheory_DiracK_infOf_sq
-- name    : GlobalTheory.CompanionTheory.DiracK.infOf_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:31:51.161367+00:00
-- url     : https://prove2.me/theorems/07ffc783-a281-47b7-8126-ae82654672e3
-- title:
--   Dirac K: inf Of sq
-- statement:
--   The Dirac K construction uses the inf Of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L616-L622
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L616-L622

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount

theorem GlobalTheory.CompanionTheory.DiracK.infOf_sq {n : ℕ} (lam : Fin n → ℤ) (s : Bool) :
    ∑ a, infOf lam s a ^ 2 = (((∑ a, (m0 lam a) ^ 2) / 4 : ℝ) : ℂ) := by sorry
