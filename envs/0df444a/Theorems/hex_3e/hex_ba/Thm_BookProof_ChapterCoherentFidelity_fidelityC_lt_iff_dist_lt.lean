-- Prove2me | Theorems.hex_3e.hex_ba.Thm_BookProof_ChapterCoherentFidelity_fidelityC_lt_iff_dist_lt
-- name    : BookProof.ChapterCoherentFidelity.fidelityC_lt_iff_dist_lt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-07T21:51:08.919007+00:00
-- url     : https://prove2.me/theorems/3eba70c5-9e93-4a77-bc8d-815d63c5d233
-- title:
--   `BookProof.ChapterCoherentFidelity.fidelityC_lt_iff_dist_lt` (q k k' : EuclideanSpace ℂ (Fin n)) : fidelityC q k < fidelityC q k' ↔ ‖q - k'‖ < ‖q - k‖
-- statement:
--   Prove the following Lean 4 theorem from `ChapterCoherentFidelity`.
--
--   `BookProof.ChapterCoherentFidelity.fidelityC_lt_iff_dist_lt` (q k k' : EuclideanSpace ℂ (Fin n)) : fidelityC q k < fidelityC q k' ↔ ‖q - k'‖ < ‖q - k‖
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterCoherentFidelity.fidelityC_lt_iff_dist_lt`.

-- Generated from ChapterCoherentFidelity.lean — theorem BookProof.ChapterCoherentFidelity.fidelityC_lt_iff_dist_lt
import Definitions.hex_65.hex_ea.Def_ChapterCoherentOverlapComplex
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
import Mathlib
import Definitions.hex_f7.hex_5a.Def_ChapterCoherentFidelity
open BookProof.ChapterCoherentFidelity


open scoped BigOperators

noncomputable section


open BookProof.ChapterCoherentOverlapComplex BookProof.ChapterSoftmaxSharpness

variable {n m : ℕ}

theorem BookProof.ChapterCoherentFidelity.fidelityC_lt_iff_dist_lt (q k k' : EuclideanSpace ℂ (Fin n)) :
    fidelityC q k < fidelityC q k' ↔ ‖q - k'‖ < ‖q - k‖ := by sorry
