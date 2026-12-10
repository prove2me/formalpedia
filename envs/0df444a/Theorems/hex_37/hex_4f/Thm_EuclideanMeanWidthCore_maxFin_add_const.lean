-- Prove2me | Theorems.hex_37.hex_4f.Thm_EuclideanMeanWidthCore_maxFin_add_const
-- name    : EuclideanMeanWidthCore.maxFin_add_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:52:56.010455+00:00
-- url     : https://prove2.me/theorems/374f75b0-48cd-580e-a779-1081a6310d91
-- title:
--   Max Fin add const (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.maxFin_add_const` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L265-L271

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.maxFin_add_const (n : Nat) (f : Fin (n + 1) → Int) (c : Int) :
    maxFin n (fun i => f i + c) = maxFin n f + c := by sorry
