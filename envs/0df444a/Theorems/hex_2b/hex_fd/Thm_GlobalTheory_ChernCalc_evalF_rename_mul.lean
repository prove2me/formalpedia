-- Prove2me | Theorems.hex_2b.hex_fd.Thm_GlobalTheory_ChernCalc_evalF_rename_mul
-- name    : GlobalTheory.ChernCalc.evalF_rename_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:13:59.270839+00:00
-- url     : https://prove2.me/theorems/2bfdd7ff-dade-5e6a-ac95-8278f06dd09f
-- title:
--   Chern Calc: eval F rename mul
-- statement:
--   The Chern Calc construction uses the eval F rename mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsEqEsymmGradedFormsFlag.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralChernFormsEqEsymmGradedFormsFlag.lean#L19-L24

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFieldDbarCohomologousTwoConnectionsStatement
import Definitions.hex_20.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRealPolyEqOfDbarCohomologousStatement
import Definitions.hex_3d.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagGradedLineChernFormsSmoothDbarClosedStatement
import Definitions.hex_3d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairGramLowerTriangularFactorStatement
import Definitions.hex_a8.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTriangularConnectionEqEsymmGradedStatement
import Definitions.hex_3c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralChernFormsEqEsymmGradedFormsFlag
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernCalc

theorem GlobalTheory.ChernCalc.evalF_rename_mul {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n) {α β : Type}
    (u : α → A.Pt → Ev n) (v : β → A.Pt → Ev n) (R : MvPolynomial α ℝ) (Q : MvPolynomial β ℝ) :
    evalF A (Sum.elim u v) (rename Sum.inl R * rename Sum.inr Q) = evalF A u R * evalF A v Q := by sorry
