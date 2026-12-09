-- Prove2me | Theorems.hex_27.hex_38.Thm_PolytopeDiameterCore_sumFin_comm
-- name    : PolytopeDiameterCore.sumFin_comm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:01:13.66234+00:00
-- url     : https://prove2.me/theorems/2738e0d7-1661-58d6-a008-3cc6a3d92155
-- title:
--   Sum Fin comm (ARR-2026-3YQHMT7VSV82FRE5)
-- statement:
--   Formalized theorem `PolytopeDiameterCore.sumFin_comm` from **Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter** (`ARR-2026-3YQHMT7VSV82FRE5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolytopeDiameterCore.lean` (`ARR-2026-3YQHMT7VSV82FRE5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter", AIRR.SCIENCE record ARR-2026-3YQHMT7VSV82FRE5, https://airr.science/papers/ARR-2026-3YQHMT7VSV82FRE5/ (DOI: 10.5281/zenodo.24651627) â€” lean/PolytopeDiameterCore.lean#L42-L54

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem PolytopeDiameterCore.sumFin_comm {m k : Nat} (M : Fin m → Fin k → Int) :
    sumFin (fun i => sumFin (fun j => M i j)) =
      sumFin (fun j => sumFin (fun i => M i j)) := by sorry
