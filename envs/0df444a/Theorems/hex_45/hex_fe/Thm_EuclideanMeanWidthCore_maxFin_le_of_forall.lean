-- Prove2me | Theorems.hex_45.hex_fe.Thm_EuclideanMeanWidthCore_maxFin_le_of_forall
-- name    : EuclideanMeanWidthCore.maxFin_le_of_forall
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:53:29.876939+00:00
-- url     : https://prove2.me/theorems/45fe19bd-e3ed-5c3b-94b5-5cd30b83b337
-- title:
--   Max Fin le of forall (ARR-2026-6KYEM760529VAR7T)
-- statement:
--   Formalized theorem `EuclideanMeanWidthCore.maxFin_le_of_forall` from **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/EuclideanMeanWidthCore.lean` (`ARR-2026-6KYEM760529VAR7T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean#L313-L321

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem EuclideanMeanWidthCore.maxFin_le_of_forall (n : Nat) (f : Fin (n + 1) → Int) (B : Int) (h : ∀ i, f i ≤ B) :
    maxFin n f ≤ B := by sorry
