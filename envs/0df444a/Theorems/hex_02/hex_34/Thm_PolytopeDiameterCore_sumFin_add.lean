-- Prove2me | Theorems.hex_02.hex_34.Thm_PolytopeDiameterCore_sumFin_add
-- name    : PolytopeDiameterCore.sumFin_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:00:39.666553+00:00
-- url     : https://prove2.me/theorems/02349b8d-cd14-517b-b3e9-b80f659ea13c
-- title:
--   Sum Fin add (ARR-2026-3YQHMT7VSV82FRE5)
-- statement:
--   Formalized theorem `PolytopeDiameterCore.sumFin_add` from **Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter** (`ARR-2026-3YQHMT7VSV82FRE5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolytopeDiameterCore.lean` (`ARR-2026-3YQHMT7VSV82FRE5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter", AIRR.SCIENCE record ARR-2026-3YQHMT7VSV82FRE5, https://airr.science/papers/ARR-2026-3YQHMT7VSV82FRE5/ (DOI: 10.5281/zenodo.24651627) â€” lean/PolytopeDiameterCore.lean#L27-L31

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem PolytopeDiameterCore.sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by sorry
