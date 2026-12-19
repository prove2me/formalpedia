-- Prove2me | Theorems.hex_0d.hex_2f.Thm_UpperTheory_V_Lit_Geo_firstGeometricCondition_of_properties
-- name    : UpperTheory.V.Lit.Geo.firstGeometricCondition_of_properties
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:03:12.266699+00:00
-- url     : https://prove2.me/theorems/0d2fd395-7be3-5685-9ce5-fcf1e48a72b3
-- title:
--   Geo: first Geometric Condition of properties
-- statement:
--   The Geo construction uses the first Geometric Condition of properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/DegreeHermitianFormula.lean#L78-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/DegreeHermitianFormula.lean#L78-L117

import Definitions.hex_f1.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PullStmt
import Definitions.hex_04.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_DegreeHermitianFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af GlobalTheory.UnitaryBC UpperTheory.V.Lit.Dr UpperTheory.V.Lit.Bor
open scoped TensorProduct GlobalTheory.CuspRep.CuspidalL2GL
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Geo

theorem UpperTheory.V.Lit.Geo.firstGeometricCondition_of_properties (h1 : PairFacts) (h2 : QhtFacts) (h3 : LevD) (h4 : BdGrowth) (h5 : Approx) (h6 : PtBd)
    (h7 : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (μ : Measure (GA E a)) [μ.IsHaarMeasure],
      IsFiniteMeasure (GlobalTheory.AutomorphicL2Unitary.quotMeasure (latticeGL E a) μ)) : G1 := by sorry
