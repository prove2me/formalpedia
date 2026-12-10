-- Prove2me | Theorems.hex_07.hex_dc.Thm_HypergraphBlowupCore_sumInt_mul_left
-- name    : HypergraphBlowupCore.sumInt_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:11:53.676812+00:00
-- url     : https://prove2.me/theorems/07dca147-1213-54e0-8508-3c85174a2614
-- title:
--   Sum Int mul left (ARR-2026-5YWR6ZMHE98PQBAM)
-- statement:
--   Formalized theorem `HypergraphBlowupCore.sumInt_mul_left` from **Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs** (`ARR-2026-5YWR6ZMHE98PQBAM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HypergraphBlowupCore.lean` (`ARR-2026-5YWR6ZMHE98PQBAM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Link-Copying, Pattern-Entropy, and Distinct-Vertex Blow-Up Certificates for Uniform Hypergraphs", AIRR.SCIENCE record ARR-2026-5YWR6ZMHE98PQBAM, https://airr.science/papers/ARR-2026-5YWR6ZMHE98PQBAM/ (DOI: 10.5281/zenodo.24650475) — lean/HypergraphBlowupCore.lean#L60-L67

import Definitions.hex_ae.hex_e6.Def_HypergraphBlowupCore_8PQBAM

open HypergraphBlowupCore

theorem HypergraphBlowupCore.sumInt_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by sorry
