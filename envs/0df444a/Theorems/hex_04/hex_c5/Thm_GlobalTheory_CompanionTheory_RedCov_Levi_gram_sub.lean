-- Prove2me | Theorems.hex_04.hex_c5.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_gram_sub
-- name    : GlobalTheory.CompanionTheory.RedCov.Levi.gram_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:29:14.01601+00:00
-- url     : https://prove2.me/theorems/04c52ca4-1de3-5966-97f2-12b848f7d185
-- title:
--   Levi: gram sub
-- statement:
--   The Levi construction uses the gram sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L394-L397
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WittFrameReduceRank.lean#L394-L397

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem GlobalTheory.CompanionTheory.RedCov.Levi.gram_sub {K : Type} [CommRing K] {n a b c d : ℕ} (s : K →+* K) (J : Matrix (Fin n) (Fin n) K)
    (U : Matrix (Fin n) (Fin a) K) (V : Matrix (Fin n) (Fin b) K) (f : Fin c → Fin a) (g : Fin d → Fin b) :
    cT s (U.submatrix id f) * J * V.submatrix id g = (cT s U * J * V).submatrix f g := by sorry
