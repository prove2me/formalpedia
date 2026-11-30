-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.not_isLineFn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:41:16.139811+00:00
-- url     : https://prove2.me/submissions/4104c831-5340-4261-b80a-7cd26313786a

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}
namespace GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
theorem _root_.solution {F : Type} [Field F] {β : c.F →+* F} {y : Sp F ⟶ Xo.XF c} {v w}
    (h : IsFramed U τ β y v w) : ¬ IsLineFn U τ (fun _ _ _ _ _ => 0) := fun h' => h'.ne F β y v w h rfl
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
