-- Prove2me | Theorems.hex_20.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_frMap
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.wtf_frMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:52:55.407127+00:00
-- url     : https://prove2.me/theorems/201a850c-adff-534f-b50e-aae3cd617f80
-- title:
--   Pullback Sections: wtf fr Map
-- statement:
--   The Pullback Sections construction uses the wtf fr Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPf.lean#L107-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/WtFieldPf.lean#L107-L168

import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.wtf_frMap (hA : TanAddSt Xo) {S : Type} [CommRing S] [Algebra c.F S] {p : TRing c.F}
    {yp : FrPt Xo c p.R} {y y' : FrPt Xo c S} {φ : p.R →ₐ[c.F] S} (hyp : FrMap φ yp y) {t : Ix Dw → Sˣ}
    (hb : FrBor t y y') {R : Type} [CommRing R] [Algebra c.F R] {α : p.R →ₐ[c.F] R} {χ : R →ₐ[c.F] S}
    (hχα : χ.comp α = φ) {z : FrPt Xo c R} (hz : FrMap α yp z) (t₀ : Ix Dw → Rˣ)
    (M : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R)
    (hd : ∀ τ i, M τ i i = t₀ (some ⟨τ, i⟩)) (hlow : ∀ τ i j, i < j → M τ i j = 0)
    (ht : ∀ i, χ (t₀ i : R) = t i) (cf : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Fin (Dw.mult τ) → S)
    (hcf : ∀ τ i, IsCombAt y.x (y.u τ) (cf τ i) (y'.u τ i)) (hM : ∀ τ i j, χ (M τ i j) = cf τ i j) :
    FrMap χ (wtf_borPt hA z t₀ M hd hlow) y' := by sorry
