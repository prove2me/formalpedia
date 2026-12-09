-- Prove2me | Theorems.hex_2b.hex_f4.Thm_PolytopeDiameterCore_sumFin_const
-- name    : PolytopeDiameterCore.sumFin_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:00:52.478218+00:00
-- url     : https://prove2.me/theorems/2bf4efe0-2776-5bcb-8501-071636998fce
-- title:
--   Sum Fin const (ARR-2026-3YQHMT7VSV82FRE5)
-- statement:
--   Formalized theorem `PolytopeDiameterCore.sumFin_const` from **Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter** (`ARR-2026-3YQHMT7VSV82FRE5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolytopeDiameterCore.lean` (`ARR-2026-3YQHMT7VSV82FRE5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter", AIRR.SCIENCE record ARR-2026-3YQHMT7VSV82FRE5, https://airr.science/papers/ARR-2026-3YQHMT7VSV82FRE5/ (DOI: 10.5281/zenodo.24651627) â€” lean/PolytopeDiameterCore.lean#L33-L40

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem PolytopeDiameterCore.sumFin_const {n : Nat} (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by sorry
