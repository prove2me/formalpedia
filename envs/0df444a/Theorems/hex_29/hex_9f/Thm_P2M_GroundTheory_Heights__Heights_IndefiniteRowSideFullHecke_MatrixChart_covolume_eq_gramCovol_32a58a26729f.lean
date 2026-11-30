-- Prove2me | Theorems.hex_29.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_eq_gramCovol_32a58a26729f
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_eq_gramCovol_32a58a26729f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:48.766332+00:00
-- url     : https://prove2.me/theorems/299f3c08-cf31-5d83-ab78-d88e1944e3d3
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart covolume eq gram Covol 32a58a26729f: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart cov
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart covolume eq gram Covol 32a58a26729f construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Matrix Chart covolume eq gram Covol 32a58a26729f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L395-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MatrixCharts/CovolumeLeadingEqGramCovolFirstBlock.lean#L395-L410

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_eq_gramCovol_32a58a26729f {g k : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ) (v : Fin k → Fin g → ℂ)
    (hv : LinearIndependent ℤ v) :
    GroundTheory.Heights₂.Heights.covolume Y v = gramCovol Y (Submodule.span ℤ (Set.range v)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«MatrixChart».«covolume_eq_gramCovol» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_covolume_eq_gramCovol_32a58a26729f
