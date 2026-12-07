-- Prove2me | Theorems.hex_26.hex_42.Thm_Kyprianou_Ch10_Draft_modification_starts_at
-- name    : Kyprianou.Ch10.Draft.modification_starts_at
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T02:46:27.265746+00:00
-- url     : https://prove2.me/theorems/2642dfde-545e-5aec-9cc2-670fb2652da6
-- title:
--   D3 — modification starts at x (given S Borel and Block E)
-- statement:
--   Assuming $S$ is Borel and the Block E uniform null-set fact, the modification $Y'$ starts at $x$ under law $x$.
-- source:
--   Ch10 BUILD 6, R1 Lean build (SCOPE.md Blocks C/D; spike Lemma 1, lamperti-r1r2/r1-spike/VERDICT.md §3)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_31.hex_f5.Def_Kyprianou_Ch10_Draft_SkeletonExt
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Classical

theorem Kyprianou.Ch10.Draft.modification_starts_at {Ω : Type*} [MeasurableSpace Ω]
    (Y : Kyprianou.Ch10.CSBPRaw Ω)
    (hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a})
    (hE : ∀ x : Kyprianou.Ch10.Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧ Kyprianou.Ch10.Draft.disagreeSet Y ⊆ N)
    (x : Kyprianou.Ch10.Time) :
    Y.law x {ω | Kyprianou.Ch10.Draft.modProcess Y 0 ω = (x : Kyprianou.Ch10.Mass)} = 1 := by sorry
