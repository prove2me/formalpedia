-- Prove2me | Theorems.hex_40.hex_00.Thm_MMSAuditStability_evalB_mulU
-- name    : MMSAuditStability.evalB_mulU
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:22:57.500726+00:00
-- url     : https://prove2.me/theorems/40006d91-18d8-5b6e-ab47-ffef9d5a61a0
-- title:
--   Eval B mul U (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.evalB_mulU` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L515-L522

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.evalB_mulU (u w : Int) (r : List Int) (Q : BPoly) :
    evalB u w (bMulU r Q) = evalP u r * evalB u w Q := by sorry
