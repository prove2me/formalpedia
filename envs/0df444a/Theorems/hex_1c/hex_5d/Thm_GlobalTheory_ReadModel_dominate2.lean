-- Prove2me | Theorems.hex_1c.hex_5d.Thm_GlobalTheory_ReadModel_dominate2
-- name    : GlobalTheory.ReadModel.dominate2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T06:40:54.153164+00:00
-- url     : https://prove2.me/theorems/1c5d4ebb-cd94-50e1-8eba-cce449c32a35
-- title:
--   Read Model: dominate2
-- statement:
--   The Read Model construction uses the dominate2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArithmeticVarietyCover.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArithmeticVarietyCover.lean#L26-L29

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompModel
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_c4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonRefinementModels
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArTopOfInduced
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_6c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelMapSurjectiveBirationalStatement
import Definitions.hex_23.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqJAndIsClosed
import Definitions.hex_25.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointHeightOfInducedBundleStatement
import Definitions.hex_cf.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricDegreeOfInducedBundleStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiPosIffOfInduced
import Definitions.hex_67.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPtHtShift
import Definitions.hex_b8.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithmeticVarietyCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.TrueGeo GlobalTheory.ArInt ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar
noncomputable section
open GlobalTheory GlobalTheory.ReadModel

theorem GlobalTheory.ReadModel.dominate2 : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M M₁ : TrueGeo.Model Y), ∃ (P : TrueGeo.Model Y) (π : P.X ⟶ M.X) (ρ : P.X ⟶ M₁.X), π ≫ M.p = P.p ∧ P.j ≫ π = M.j ∧ ρ ≫ M₁.p = P.p ∧ P.j ≫ ρ = M₁.j := by sorry
