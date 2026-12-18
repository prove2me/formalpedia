-- Prove2me | Theorems.hex_12.hex_c9.Thm_GlobalTheory_VdmCut_prod_lin
-- name    : GlobalTheory.VdmCut.prod_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:53:41.346491+00:00
-- url     : https://prove2.me/theorems/12c9819f-3231-522c-8e46-5063a45af631
-- title:
--   Vdm Cut: prod lin
-- statement:
--   The Vdm Cut construction uses the prod lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMaximalIdealOfTop.lean#L149-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMaximalIdealOfTop.lean#L149-L151

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUnique
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosureOfCoheightField
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_d5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionCycleFormulaProjectiveStatement
import Definitions.hex_56.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimFiberStalkEqQuotient
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_74.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FlatLength
import Definitions.hex_10.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMaximalIdealOfTop
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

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
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VdmCut
open TopologicalSpace GlobalTheory.VdmWd
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.VdmCut.prod_lin {e : ℕ} (c : Fin e → ι → ℝ) :
    ∏ j, lin (c j) = ∑ a : Fin e → ι, (∏ j, c j (a j)) • ∏ j, MvPolynomial.X (a j) := by sorry
