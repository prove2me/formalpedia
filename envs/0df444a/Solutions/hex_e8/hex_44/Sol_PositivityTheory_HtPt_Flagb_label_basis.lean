-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.label_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:22:59.081535+00:00
-- url     : https://prove2.me/submissions/b3f6a941-65ce-4bb0-a0a6-3d8ae70b8f28

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_87.hex_4e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbLoc
import Definitions.hex_f7.hex_b8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbGeo
import Definitions.hex_4e.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ChartMonNeZero
import Theorems.hex_b9.hex_62.Thm_PositivityTheory_HtPt_Flagb_prj_mem
import Theorems.hex_09.hex_cf.Thm_PositivityTheory_HtPt_Flagb_prj_of_mem
import Theorems.hex_f1.hex_ea.Thm_PositivityTheory_HtPt_Flagb_eigProj_eq_comp
import Theorems.hex_4e.hex_93.Thm_PositivityTheory_HtPt_Flagb_span_flag
import Theorems.hex_2d.hex_f5.Thm_PositivityTheory_HtPt_Flagb_locFrame
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d2.hex_37.Thm_PositivityTheory_HtPt_Flagb_exists_basis_frames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐}
variable {p : ℕ} {o : Type} [CommRing o] [Algebra o Ω]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution [Fact p.Prime] (hpS : p ∈ S)
    (ho : ∀ x : Ω, x ∈ (algebraMap o Ω).range ↔ ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ x = (a : Ω) / (b : Ω))
    {Dc : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0},
      HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)}
    (hD : IsHTFamily 𝔐 p o Dc) (hfree : HTFree 𝔐 p) (Fl : 𝔐.Flag) (t : {s : ∀ k, J k // mseg y s ≠ 0})
    (s : CMType H ⊕ CMType H) (σ' : E →+* Ω) (hσ : ∀ a : 𝓞 E, σ' a = 𝔐.emb s (H.bar a)) (d : Ω) (hd : d ≠ 0)
    (g : Fin (labelRk D s) → Ω) (hg0 : ∀ i, g i ≠ 0)
    (hfib : ∀ q, InChart 𝔐.ξ (mseg y) t.1 q → OverZp 𝔐 p q → ∀ e, e ∈ 𝔐.HT p s q ↔
      d • e ∈ 𝔐.M.htDual 𝔐.t.PP.L (p ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) q)
    (hoff : ∀ q, InChart 𝔐.ξ (mseg y) t.1 q → OverZp 𝔐 p q → ¬ InFibre 𝔐.ξ p q →
      unitAt 𝔐.ξ q d ∧ ∀ x : E, σ' x ∈ regAt 𝔐.ξ q)
    (hg : ∀ q, InChart 𝔐.ξ (mseg y) t.1 q → ∀ i τ, ((𝔐.V s).gr (Fl.b s) i).IsGenAt q τ →
      τ / g i ∈ regAt 𝔐.ξ q ∧ g i / τ ∈ regAt 𝔐.ξ q) :
    ∃ n : Module.Basis (Fin (labelRk D s)) (chartRing o (mseg y) t.1) ((Dc t).omHT σ'),
      ∀ i, (∀ j < i, (n i).1 (Fl.b s j) = 0) ∧ (n i).1 (Fl.b s i) = (d * g i)⁻¹ := by
  refine exists_basis_frames (prj 𝔐 σ') (Fl.b s) (fun e => span_flag Fl s ▸ prj_mem hσ e)
    (fun e he => prj_of_mem hσ (span_flag Fl s ▸ he)) _ ?_ d hd g hg0
    (locFrame hpS ho hD hfree Fl t s σ' hσ d hd g hfib hoff hg)
  rintro _ ⟨w, -, rfl⟩
  show eigProj (Dc t).ρΩ σ' w ∘ₗ _ = eigProj (Dc t).ρΩ σ' w
  rw [eigProj_eq_comp (Dc t).ρΩ (hD.act t) σ']
  ext x
  simp only [LinearMap.comp_apply, prj_of_mem hσ (prj_mem hσ x)]
end PositivityTheory.HtPt.Flagb
