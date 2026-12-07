-- Prove2me | Theorems.hex_32.hex_49.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_g_unitary
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.Fr.g_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:12.72257+00:00
-- url     : https://prove2.me/theorems/3249c5fb-02c9-5736-9abf-e348c02bfebc
-- title:
--   Fr: g unitary
-- statement:
--   The Fr construction uses the g unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L182-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L182-L198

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
variable {R : Type} [CommRing R] {n m : ℕ}
variable {s : R →+* R} {J : Matrix (Fin n) (Fin n) R} {J' : Matrix (Fin m) (Fin m) R}
  {P : Matrix (Fin n) (Fin m) R} {Q : Matrix (Fin m) (Fin n) R} {x y : Matrix (Fin n) (Fin 1) R}
variable {M M' : Matrix (Fin n) (Fin n) R} {β β' : R}

theorem GlobalTheory.CompanionTheory.RedCov.Levi.Fr.g_unitary (h : Fr s J J' P Q x y) (h1 : M * M' = 1) (hU : cT s M * J * M = J) (hx' : M' * x = β' • x) :
    cT s (Q * M * P) * J' * (Q * M * P) = J' := by sorry
