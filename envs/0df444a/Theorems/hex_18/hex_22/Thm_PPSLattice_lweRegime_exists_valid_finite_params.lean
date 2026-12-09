-- Prove2me | Theorems.hex_18.hex_22.Thm_PPSLattice_lweRegime_exists_valid_finite_params
-- name    : PPSLattice.lweRegime_exists_valid_finite_params
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:33:13.013516+00:00
-- url     : https://prove2.me/theorems/1822afce-e1aa-5210-9af7-c27f1ca160f4
-- title:
--   Valid paired LWE parameters with exact finite-sampler noise margins
-- statement:
--   For any base LWE regime with positive stretched-exponential modulus-to-noise exponent and ordinary LWE hardness, there are valid parameters for Construction 4.6 that inherit its adaptive LWE hardness and give the finite sampler's exact decryption budget and strict guarded-tag separation.
-- source:
--   Parameter subsection and Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Mathlib
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_49.hex_6d.Def_PPSLattice_LWERegime
import Definitions.hex_3b.hex_11.Def_PPSLattice_LWEHard
import Definitions.hex_5a.hex_3c.Def_PPSLattice_LWEHardFor

theorem PPSLattice.lweRegime_exists_valid_finite_params (ε : ℝ) (q χ : ℕ → ℕ) (hε : 0 < ε) (hreg : PPSLattice.LWERegime ε q χ)
    (hLWE : PPSLattice.LWEHard q χ) (c : ℕ) :
    ∃ P : PPSLattice.Params, P.Valid c ∧ PPSLattice.LWEHardFor P ∧
      ∀ lam N, 1 ≤ N →
        (P.m lam N * (P.chit lam N)^2).sqrt +
          Nat.clog 2 N * P.m lam N * P.m lam N * (2*(P.chi lam N)^2+lam) *
            (P.m lam N)^(c*(PPSLattice.dmax N+1)) ≤ P.B lam N ∧
        4*P.B lam N+3 < P.q lam N := by sorry
