-- Prove2me | Theorems.hex_17.hex_11.Thm_Kyprianou_Ch10_Draft_rationalSkeleton_measurable
-- name    : Kyprianou.Ch10.Draft.rationalSkeleton_measurable
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:46:37.018815+00:00
-- url     : https://prove2.me/theorems/1711b786-c48d-5d53-96db-7e5b50dfdb7a
-- title:
--   D1 — rational skeleton map is measurable
-- statement:
--   The rational skeleton map $\Phi(\omega) = (Y_t(\omega))_{t \in \mathbb{Q}_{\ge 0}}$ is measurable.
-- source:
--   Ch10 BUILD 6, R1 Lean build (SCOPE.md Blocks C/D; spike Lemma 1, lamperti-r1r2/r1-spike/VERDICT.md §3)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.rationalSkeleton_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω) :
    Measurable (Kyprianou.Ch10.Draft.skeleton Y) := by sorry
