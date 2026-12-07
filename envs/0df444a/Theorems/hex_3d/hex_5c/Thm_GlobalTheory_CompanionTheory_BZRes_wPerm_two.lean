-- Prove2me | Theorems.hex_3d.hex_5c.Thm_GlobalTheory_CompanionTheory_BZRes_wPerm_two
-- name    : GlobalTheory.CompanionTheory.BZRes.wPerm_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:47:47.479513+00:00
-- url     : https://prove2.me/theorems/3d5c1c30-a188-5fed-9608-646d3fed270e
-- title:
--   BZRes: w Perm two
-- statement:
--   The BZRes construction uses the w Perm two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemHPGIffConjugateParabolic.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemHPGIffConjugateParabolic.lean#L17-L19

import Mathlib
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_ec.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHPGIffConjugateParabolic
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes

theorem GlobalTheory.CompanionTheory.BZRes.wPerm_two {i t : ℕ} (h : (i + 1) + t = i + t + 1) (x : Σ x, Two (Fin (i + 1)) (Fin t) x) :
    wPerm h (two (stdSum h) x) = ePG i t x := by sorry
