-- Prove2me | Theorems.hex_2e.hex_7b.Thm_OV99_evalPoly_addTerm
-- name    : OV99.evalPoly_addTerm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:53:10.066931+00:00
-- url     : https://prove2.me/theorems/2e7b5934-4cb1-598f-9cc8-6f42a13814f4
-- title:
--   Eval Poly add Term (ARR-2026-7RC2XVPZS898Y83V)
-- statement:
--   Formalized theorem `OV99.evalPoly_addTerm` from **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L158-L187

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.evalPoly_addTerm (env : Nat → Int) (c : Int) (m : Mono) (p : Poly) :
    evalPoly env (addTerm c m p) = c * evalMono env m + evalPoly env p := by sorry
