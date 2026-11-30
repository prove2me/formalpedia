-- Prove2me | Theorems.hex_1c.hex_32.Thm_GlobalTheory_CompanionTheory_DiracK_sq_sym
-- name    : GlobalTheory.CompanionTheory.DiracK.sq_sym
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:05:52.653273+00:00
-- url     : https://prove2.me/theorems/1c328f4c-96b6-526d-bf58-0b13356db0fa
-- title:
--   Dirac K: sq sym
-- statement:
--   The Dirac K construction uses the sq sym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L261-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L261-L275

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

theorem GlobalTheory.CompanionTheory.DiracK.sq_sym {I : Type} [Fintype I] {A : Type} [Ring A] (P G : I → A) (h : ∀ i j, P i * G j = G j * P i) :
    (∑ i, P i * G i) * (∑ i, P i * G i) + (∑ i, P i * G i) * (∑ i, P i * G i) =
      ∑ i, ∑ j, P i * P j * (G i * G j + G j * G i) - ∑ i, ∑ j, (P i * P j - P j * P i) * (G i * G j + G j * G i) +
        ∑ i, ∑ j, (P i * P j - P j * P i) * (G i * G j) := by sorry
