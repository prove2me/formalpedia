-- Prove2me | Theorems.hex_40.hex_bb.Thm_MMSAuditStability_evalHom_homMulLin
-- name    : MMSAuditStability.evalHom_homMulLin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:22:39.726578+00:00
-- url     : https://prove2.me/theorems/40bbb23b-e163-50b8-aa16-bb5a2627cb54
-- title:
--   Eval Hom hom Mul Lin (ARR-2026-512FGKBPZW99VAFE)
-- statement:
--   Formalized theorem `MMSAuditStability.evalHom_homMulLin` from **Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effective Stability Constants** (`ARR-2026-512FGKBPZW99VAFE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MMSAuditStabilitySharp.lean` (`ARR-2026-512FGKBPZW99VAFE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Lean 4 Symbolic Audit of Fan-Chen's Proof of the Manickam-Miklos-Singhi Conjecture, Constructive Lower Bound C_opt >= 209/34, and Explicit Effec", AIRR.SCIENCE record ARR-2026-512FGKBPZW99VAFE, https://airr.science/papers/ARR-2026-512FGKBPZW99VAFE/ (DOI: 10.5281/zenodo.24731752) — lean/MMSAuditStabilitySharp.lean#L335-L343

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem MMSAuditStability.evalHom_homMulLin (x y A B : Int) (p : List Int) :
    evalHom x y (homMulLin A B p) = (A * x + B * y) * evalHom x y p := by sorry
