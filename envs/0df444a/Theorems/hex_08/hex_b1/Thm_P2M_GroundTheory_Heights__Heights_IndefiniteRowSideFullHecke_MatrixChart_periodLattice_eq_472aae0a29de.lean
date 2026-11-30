-- Prove2me | Theorems.hex_08.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_periodLattice_eq_472aae0a29de
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_periodLattice_eq_472aae0a29de
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:03.616909+00:00
-- url     : https://prove2.me/theorems/08b126eb-e31e-5fcb-a8fc-579fb8efff24
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart period Lattice eq 472aae0a29de: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart period L
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart period Lattice eq 472aae0a29de construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart period Lattice eq 472aae0a29de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L278-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L278-L302

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_periodLattice_eq_472aae0a29de {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    GroundTheory.Heights₂.Heights.periodLattice τ = (_root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart.periodLattice τ : Set (Fin g → ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«periodLattice_eq» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_periodLattice_eq_472aae0a29de
