-- Prove2me | Theorems.hex_07.hex_59.Thm_Immanant2QuotientRG_evalPoly_trim
-- name    : Immanant2QuotientRG.evalPoly_trim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:06:31.716784+00:00
-- url     : https://prove2.me/theorems/07592257-6774-5839-9f84-9f1469ecd17f
-- title:
--   Eval Poly trim (ARR-2026-7ZD86H248892ZVHX)
-- statement:
--   Formalized theorem `Immanant2QuotientRG.evalPoly_trim` from **2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Immanant Matching Polynomials** (`ARR-2026-7ZD86H248892ZVHX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Immanant2QuotientRG.lean` (`ARR-2026-7ZD86H248892ZVHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Quotient Renormalization-Group Self-Similarity, Exact 2-Abacus Hook Factorization, and All-n Real-Rootedness Classification of Weight-3 and Weight-4 Signed Im", AIRR.SCIENCE record ARR-2026-7ZD86H248892ZVHX, https://airr.science/papers/ARR-2026-7ZD86H248892ZVHX/ — src/Immanant2QuotientRG.lean#L145-L165

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem Immanant2QuotientRG.evalPoly_trim (p : List Int) (x : Int) :
    evalPoly (polyTrim p) x = evalPoly p x := by sorry
