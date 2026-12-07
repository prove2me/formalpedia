-- Prove2me | Theorems.hex_07.hex_a8.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_exists_fr
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.exists_fr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:01.667111+00:00
-- url     : https://prove2.me/theorems/07a8f2c4-0b31-5857-8a80-c2b153691573
-- title:
--   Levi: exists fr
-- statement:
--   The Levi construction uses the exists fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L325-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L325-L361

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {K : Type} [Field K] {n m : ℕ}

theorem GlobalTheory.CompanionTheory.RedCov.Levi.exists_fr {s : K →+* K} (ss : ∀ a, s (s a) = a) {J : Matrix (Fin n) (Fin n) K} (herm : cT s J = J)
    {x y : Matrix (Fin n) (Fin 1) K} (xx : cT s x * J * x = 0) (yy : cT s y * J * y = 0) (xy : cT s x * J * y = 1) :
    ∃ (m : ℕ) (J' : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin n) (Fin m) K) (Q : Matrix (Fin m) (Fin n) K),
      Fr s J J' P Q x y := by sorry
