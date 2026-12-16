-- Prove2me | Theorems.hex_04.hex_a2.Thm_GlobalTheory_ShFam_Horiz_y0_specializes
-- name    : GlobalTheory.ShFam.Horiz.y0_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:30:48.181388+00:00
-- url     : https://prove2.me/theorems/04a21b9a-f334-5a76-8f14-9824db8d1779
-- title:
--   Horiz: y0 specializes
-- statement:
--   The Horiz construction uses the y0 specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagTorusAlgebraicallyClosed.lean#L24-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagTorusAlgebraicallyClosed.lean#L24-L37

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_18.hex_1b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NoBase
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosed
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Horiz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}

theorem GlobalTheory.ShFam.Horiz.y0_specializes (C : FlagCpt Z e) (s₀ : Sp C.Y.Fn) {w : C.Y.X} {ξ : Xo.XF c} (h : C.π w = Z.jQ ξ) :
    (letI := (constF e C.Y).toAlgebra; GlobalTheory.AllWt.ptF C.y0) s₀ ⤳ ξ := by sorry
