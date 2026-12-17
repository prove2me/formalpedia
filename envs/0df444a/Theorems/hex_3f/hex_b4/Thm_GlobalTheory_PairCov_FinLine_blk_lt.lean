-- Prove2me | Theorems.hex_3f.hex_b4.Thm_GlobalTheory_PairCov_FinLine_blk_lt
-- name    : GlobalTheory.PairCov.FinLine.blk_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:01:03.861616+00:00
-- url     : https://prove2.me/theorems/3fb4349b-6d88-50c7-a1b5-a1735ebb3e5e
-- title:
--   Fin Line: blk lt
-- statement:
--   The Fin Line construction uses the blk lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeDegree.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairCoverHodgeDegree.lean#L20-L22

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrNormOfTri
import Definitions.hex_0e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairCoverHodgeDegree
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PairCov GlobalTheory.PairCov.FinLine
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.BcRead.FinPl

theorem GlobalTheory.PairCov.FinLine.blk_lt {m : ℕ} {i k l : Fin m} : blk i k < blk i l ↔ (k < i ∧ i ≤ l) ∨ (k = i ∧ i < l) := by sorry
