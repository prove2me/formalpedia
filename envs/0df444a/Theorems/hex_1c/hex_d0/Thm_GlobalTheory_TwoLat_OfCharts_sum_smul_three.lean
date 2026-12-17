-- Prove2me | Theorems.hex_1c.hex_d0.Thm_GlobalTheory_TwoLat_OfCharts_sum_smul_three
-- name    : GlobalTheory.TwoLat.OfCharts.sum_smul_three
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:55:09.734609+00:00
-- url     : https://prove2.me/theorems/1cd024a4-a034-5b35-83e1-0851e2e54d22
-- title:
--   Of Charts: sum smul three
-- statement:
--   The Of Charts construction uses the sum smul three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelGenericFibreIso.lean#L39-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelGenericFibreIso.lean#L39-L47

import Mathlib
import Definitions.hex_da.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCoordMat
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelGenericFibreIso
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwoLat GlobalTheory.TwoLat.OfCharts

theorem GlobalTheory.TwoLat.OfCharts.sum_smul_three {K N : Type} [CommRing K] {_ : AddCommMonoid N} {_ : Module K N} {r : ℕ} {P : Fin r → K}
    {A Q : Fin r → Fin r → K} {u u' v : Fin r → N} {w : N} (e1 : w = ∑ a, P a • u a)
    (e2 : ∀ a, u a = ∑ b, A a b • u' b) (e3 : ∀ b, u' b = ∑ k, Q b k • v k) :
    w = ∑ k, (∑ a, ∑ b, P a * (A a b * Q b k)) • v k := by sorry
