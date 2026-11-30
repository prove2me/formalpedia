-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.isFlatGen_scaleOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:53:29.407501+00:00
-- url     : https://prove2.me/submissions/db801f82-1048-4ceb-8745-58b7854e8509

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
import Theorems.hex_96.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_isLineFn_scaleOn
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
variable {U : Set (Xo.XF c)} {τ : E →+* ℂ} {φ : FrameFn Xo c} {a : c.F}
namespace GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
theorem _root_.solution {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty}
    {i : Fin FU.n} (Z : Set (Xo.XF c)) (ha : a ≠ 0) (h : IsFlatGen U τ φ FU i)
    (hZ : ∀ P (y : Sp ℂ ⟶ Xo.XF c), IsPeriod (FU.Di i) ty P → under y = FU.u i P →
      y ≫ pullback.snd _ _ = spMap (algebraMap c.F ℂ) → ¬ Set.range y ⊆ Z) :
    IsFlatGen U τ (scaleOn Z a φ) FU i where
  mem := h.mem
  line := isLineFn_scaleOn Z ha h.line
  flat := by
    obtain ⟨e, ρ, he, hc⟩ := h.flat
    refine ⟨e, ρ, he, fun P y v w V W C Fm B h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    rw [← hc P y v w V W C Fm B h1 h2 h3 h4 h5 h6 h7 h8]
    simp only [scaleOn, if_neg (hZ P y h1 h2 h3.1), _root_.one_mul]
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
