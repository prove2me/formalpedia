-- Prove2me | Theorems.hex_3c.hex_30.Thm_GlobalTheory_FramePairGram_isComb_ofFrPt
-- name    : GlobalTheory.FramePairGram.isComb_ofFrPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:29:32.440699+00:00
-- url     : https://prove2.me/theorems/3c302d36-d475-56a8-ac8f-de40d42d8410
-- title:
--   Frame Pair Gram: is Comb of Fr Pt
-- statement:
--   The Frame Pair Gram construction uses the is Comb of Fr Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramePointCombinationMatrix.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramePointCombinationMatrix.lean#L57-L66

import Mathlib
import Definitions.hex_51.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChangeImports
import Definitions.hex_4c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExpFourClauses
import Definitions.hex_c5.hex_5d.Def_Formalism_LocalToGlobal_ProjectiveLattices_OpenRowsFree
import Definitions.hex_a5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramePointCombinationMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.FramePairGram
open Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.FramePairGram
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}

theorem GlobalTheory.FramePairGram.isComb_ofFrPt {S : Type} [CommRing S] [Algebra c.F S] (y' : FrPt Xo c S) {x' : Sp S ⟶ Z.X}
    (hx' : GlobalTheory.AllWt.ptF y' ≫ Z.jQ ≫ genι Z = x') (τ : E →+* ℂ) (a : Fin (Dw.mult τ) → S)
    {w : Sp (DualNumber S) ⟶ Xo.univ.t.G.left} (hv : IsTanAtG Xo.univ.t y'.x w)
    (hc : IsCombAtG Xo.univ.t y'.x (y'.u τ) a w) :
    IsCombAtG Z.t x' ((EigFrame.ofFrPt Z y' hx').v τ) a (tv (lieEquiv Z y' hx' (tanOf hv))).left := by sorry
