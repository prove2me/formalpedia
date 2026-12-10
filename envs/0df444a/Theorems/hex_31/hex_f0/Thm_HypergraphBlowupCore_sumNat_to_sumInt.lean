-- Prove2me | Theorems.hex_31.hex_f0.Thm_HypergraphBlowupCore_sumNat_to_sumInt
-- name    : HypergraphBlowupCore.sumNat_to_sumInt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:12:31.940726+00:00
-- url     : https://prove2.me/theorems/31f04ba4-9cf7-5143-86ab-13568496e13f
-- title:
--   Sum Nat to sum Int (ARR-2026-5YWR6ZMHE98PQBAM)
-- statement:
--   Formalized theorem `HypergraphBlowupCore.sumNat_to_sumInt` from **Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs** (`ARR-2026-5YWR6ZMHE98PQBAM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L99-L104

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.sumNat_to_sumInt (n : Nat) (f : Fin n → Nat) :
    (sumNat n f : Int) = sumInt n (fun i => (f i : Int)) := by sorry
