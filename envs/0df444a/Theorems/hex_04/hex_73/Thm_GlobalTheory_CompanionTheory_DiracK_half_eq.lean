-- Prove2me | Theorems.hex_04.hex_73.Thm_GlobalTheory_CompanionTheory_DiracK_half_eq
-- name    : GlobalTheory.CompanionTheory.DiracK.half_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:05:41.744295+00:00
-- url     : https://prove2.me/theorems/04736ae1-2455-50d8-9907-cb1f3b46f9c4
-- title:
--   Dirac K: half eq
-- statement:
--   The Dirac K construction uses the half eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L19-L21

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
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] (g : Fin n → Fin n → A)
omit [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CompanionTheory.DiracK.half_eq {M : Type} [AddCommGroup M] [Module ℂ M] {x y : M} (h : x + x = y + y) : x = y := by sorry
