-- Prove2me | Theorems.hex_1f.hex_34.Thm_HypergraphBlowupCore_sumInt_const
-- name    : HypergraphBlowupCore.sumInt_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:12:14.282291+00:00
-- url     : https://prove2.me/theorems/1f344ca5-7c94-5840-b159-6bc13d7a93df
-- title:
--   Sum Int const (ARR-2026-5YWR6ZMHE98PQBAM)
-- statement:
--   Formalized theorem `HypergraphBlowupCore.sumInt_const` from **Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs** (`ARR-2026-5YWR6ZMHE98PQBAM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L69-L75

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by sorry
