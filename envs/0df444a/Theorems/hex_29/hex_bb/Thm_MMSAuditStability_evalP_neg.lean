-- Prove2me | Theorems.hex_29.hex_bb.Thm_MMSAuditStability_evalP_neg
-- name    : MMSAuditStability.evalP_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:19:29.712053+00:00
-- url     : https://prove2.me/theorems/29bb40ed-879d-57cc-a1fe-8e60c3976b6e
-- title:
--   Eval P neg (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.evalP_neg` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L83-L89

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.evalP_neg (x : Int) (p : List Int) :
    evalP x (polyNeg p) = -evalP x p := by sorry
