-- Prove2me | Theorems.hex_23.hex_ee.Thm_MMSAuditStability_evalB_sub
-- name    : MMSAuditStability.evalB_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:22:51.589764+00:00
-- url     : https://prove2.me/theorems/23eee5d9-e9da-5fd4-a16d-1cba7cf4b4da
-- title:
--   Eval B sub (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.evalB_sub` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L503-L505

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.evalB_sub (u w : Int) (P Q : BPoly) :
    evalB u w (bSub P Q) = evalB u w P - evalB u w Q := by sorry
