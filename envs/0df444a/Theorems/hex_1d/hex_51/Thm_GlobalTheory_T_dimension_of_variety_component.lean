-- Prove2me | Theorems.hex_1d.hex_51.Thm_GlobalTheory_T_dimension_of_variety_component
-- name    : GlobalTheory.T.dimension_of_variety_component
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:16:52.839056+00:00
-- url     : https://prove2.me/theorems/1d51c8bc-2ef5-57bf-a795-f03368a8a177
-- title:
--   T: dimension of variety component
-- statement:
--   The T construction uses the dimension of variety component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimensionOfVarietyComponentStatement.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimensionOfVarietyComponentStatement.lean#L11-L13

import Mathlib
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfVarietyComponent
import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_ac.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfVarietyComponentStatement
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dimension_of_variety_component : ∀ (D : D7) (O : Setup D), O.Core → ∀ c : O.s.Comp,
    dimGr D.what₂.Tau O.N O.j + ∑ σ : D.host.E →+* ℂ, O.S.Dw.mult σ * (O.S.Dw.mult σ - 1) / 2 = (O.var c).dim := by sorry
