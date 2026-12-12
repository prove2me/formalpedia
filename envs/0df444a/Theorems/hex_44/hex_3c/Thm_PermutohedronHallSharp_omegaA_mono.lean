-- Prove2me | Theorems.hex_44.hex_3c.Thm_PermutohedronHallSharp_omegaA_mono
-- name    : PermutohedronHallSharp.omegaA_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:27:58.997744+00:00
-- url     : https://prove2.me/theorems/443cc09b-5f26-5520-af61-ef063b7b87d1
-- title:
--   Omega A mono: Monotonicity of `omegaA`: `1 <= a <= b -> omegaA a <= omegaA b`
-- statement:
--   Monotonicity of `omegaA`: `1 <= a <= b -> omegaA a <= omegaA b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.omegaA_mono` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L111-L121

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.omegaA_mono (a b : Nat) (ha : a ≥ 1) (hab : a ≤ b) :
    omegaA a ≤ omegaA b := by sorry
