-- Prove2me | Theorems.hex_23.hex_28.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_ext_cols
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.ext_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:29:28.944272+00:00
-- url     : https://prove2.me/theorems/23280b17-5c5d-57af-b8d4-f7f498bf2284
-- title:
--   Levi: ext cols
-- statement:
--   The Levi construction uses the ext cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L263-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L263-L267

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
variable {r : ℕ}

theorem GlobalTheory.CompanionTheory.RedCov.Levi.ext_cols {k : Type} {M N : Matrix k (Fin (r + 1)) R} (h1 : hd M = hd N) (h2 : tl M = tl N) : M = N := by sorry
