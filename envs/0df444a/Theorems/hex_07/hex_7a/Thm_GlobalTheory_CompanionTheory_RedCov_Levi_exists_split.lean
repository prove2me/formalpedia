-- Prove2me | Theorems.hex_07.hex_7a.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_exists_split
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.exists_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:30:45.251264+00:00
-- url     : https://prove2.me/theorems/077a9234-2995-56aa-92a7-ecd2fdd3fd02
-- title:
--   Levi: exists split
-- statement:
--   The Levi construction uses the exists split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L301-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L301-L323

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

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

theorem GlobalTheory.CompanionTheory.RedCov.Levi.exists_split (A : Matrix (Fin n) (Fin n) K) (hA : A * A = A) :
    ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) K) (Q : Matrix (Fin m) (Fin n) K), P * Q = A ∧ Q * P = 1 := by sorry
