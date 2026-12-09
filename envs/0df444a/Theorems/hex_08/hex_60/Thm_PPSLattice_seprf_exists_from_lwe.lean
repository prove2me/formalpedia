-- Prove2me | Theorems.hex_08.hex_60.Thm_PPSLattice_seprf_exists_from_lwe
-- name    : PPSLattice.seprf_exists_from_lwe
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T01:55:56.621+00:00
-- url     : https://prove2.me/theorems/086065a8-6f82-572a-89b1-fb8467480139
-- title:
--   Somewhere-equivocal PRF from the mission LWE regime
-- statement:
--   Under the fixed LWE regime and its decisional hardness assumption, construct a finite-coin somewhere-equivocal PRF with exact correctness, uniform polynomial-time implementation, computational key-game security, and quadratic key size per output bit.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorem 4.3 and its use in Theorems 4.13 and 4.26.

import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem PPSLattice.seprf_exists_from_lwe {ε : ℝ} (hε : 0 < ε) {q χ : ℕ → ℕ}
    (h : LWERegime ε q χ) (hLWE : LWEHard q χ) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo := by sorry
