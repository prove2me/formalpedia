-- Prove2me | Theorems.hex_3e.hex_b6.Thm_GlobalTheory_TwoLat_GrGlue_span_mono
-- name    : GlobalTheory.TwoLat.GrGlue.span_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:10:07.532733+00:00
-- url     : https://prove2.me/theorems/3eb6ed31-2d29-585b-abe6-90ef549b088c
-- title:
--   Gr Glue: span mono
-- statement:
--   The Gr Glue construction uses the span mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelChangeOfFieldPointsA.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelChangeOfFieldPointsA.lean#L77-L87

import Mathlib
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocGrLat
import Definitions.hex_34.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFlagged
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_f3.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityCriterionNormalModel
import Definitions.hex_83.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightFirst
import Definitions.hex_a1.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleGluingCocycle
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightSecond
import Definitions.hex_eb.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticModelFlagHeightThirdStatement
import Definitions.hex_8d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelChangeOfFieldPointsA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open GlobalTheory GlobalTheory.TwoLat GlobalTheory.TwoLat.GrGlue
open GlobalTheory.ShFam.Pad.Guard GlobalTheory.TangentOrigin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β)

theorem GlobalTheory.TwoLat.GrGlue.span_mono {C : Type} [NormedField C] [IsUltrametricDist C] {x : Sp C ⟶ Z.X} {r : ℕ}
    {u u' : Fin r → (Sp (DualNumber C) ⟶ Z.t.G.left)} (hu : ∀ i, IsTanAtG Z.t x (u i)) (hu' : ∀ i, IsTanAtG Z.t x (u' i))
    (A : Matrix (Fin r) (Fin r) C) (hA : ∀ a i, ‖A a i‖ ≤ 1) (h : ∀ i, IsCombAtG Z.t x u (fun a => A a i) (u' i))
    {w : Sp (DualNumber C) ⟶ Z.t.G.left} (hw : IsTanAtG Z.t x w)
    (hb : ∃ b : Fin r → C, (∀ i, ‖b i‖ ≤ 1) ∧ IsCombAtG Z.t x u' b w) :
    ∃ a : Fin r → C, (∀ i, ‖a i‖ ≤ 1) ∧ IsCombAtG Z.t x u a w := by sorry
