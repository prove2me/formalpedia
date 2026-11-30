-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.FlatModel.isFlatGen_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:26.296552+00:00
-- url     : https://prove2.me/submissions/bec4cef0-6af6-457c-9b8d-c8c06ab2f958

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_f8.hex_dc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsLineFnZero
import Theorems.hex_af.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_baseOf_eq
import Theorems.hex_14.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Fl_FlatModel_isLineFn_scale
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
    {i : Fin FU.n} (ha : a ≠ 0) (h : IsFlatGen U τ φ FU i) : IsFlatGen U τ (scale a φ) FU i where
  mem := h.mem
  line := isLineFn_scale ha h.line
  flat := by
    obtain ⟨e, ρ, he, hc⟩ := h.flat
    refine ⟨e, (a : ℂ) * ρ, he, fun P y v w V W C Fm B h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    rw [← hc P y v w V W C Fm B h1 h2 h3 h4 h5 h6 h7 h8]
    simp only [scale, baseOf_eq h3.1, _root_.mul_assoc]
    rfl
end GlobalTheory.CompanionTheory.Ar.Fl.FlatModel
