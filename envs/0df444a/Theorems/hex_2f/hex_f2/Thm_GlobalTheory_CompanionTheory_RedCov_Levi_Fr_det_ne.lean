-- Prove2me | Theorems.hex_2f.hex_f2.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_det_ne
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.Fr.det_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:05.888201+00:00
-- url     : https://prove2.me/theorems/2ff20f5f-b721-5639-bb47-c1eb4b5a5541
-- title:
--   Fr: det ne
-- statement:
--   The Fr construction uses the det ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L366-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L366-L374

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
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
variable {s : K →+* K} {J : Matrix (Fin n) (Fin n) K} {J' : Matrix (Fin m) (Fin m) K}
  {P : Matrix (Fin n) (Fin m) K} {Q : Matrix (Fin m) (Fin n) K} {x y : Matrix (Fin n) (Fin 1) K}

theorem GlobalTheory.CompanionTheory.RedCov.Levi.Fr.det_ne (h : Fr s J J' P Q x y) (hJ : J.det ≠ 0) : J'.det ≠ 0 := by sorry
