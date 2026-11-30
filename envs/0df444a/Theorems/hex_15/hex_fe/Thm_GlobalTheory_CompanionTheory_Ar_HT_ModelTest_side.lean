-- Prove2me | Theorems.hex_15.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_HT_ModelTest_side
-- name    : GlobalTheory.CompanionTheory.Ar.HT.ModelTest.side
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:20:39.027147+00:00
-- url     : https://prove2.me/theorems/15fe1b9f-0ff6-4352-bc3a-1fa77cd7c41e
-- title:
--   Model Test: side
-- statement:
--   The Model Test construction uses the side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L95-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/OverZpOfInFibre.lean#L95-L106

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverZpOfInFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.ModelTest
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω} (𝔐 : HodgeCpt Y S y)
variable {𝔐} {p : ℕ} {o : Type} [CommRing o] [Algebra o Ω]
  {Dc Dc' : ∀ s : {s : ∀ k, J k // mseg y s ≠ 0},
      HTChart (chartRing o (mseg y) s.1) Ω (cmConj E) p (𝔐.R p) (D.p + D.q) (Module.Dual Ω 𝔐.Li)}

theorem GlobalTheory.CompanionTheory.Ar.HT.ModelTest.side (h : IsHTFamily 𝔐 p o Dc) (s) (σ : 𝓞 E →+* Ω) (w : Module.Dual Ω 𝔐.Li)
    (hw : ∀ a, (Dc s).ρΩ a w = σ a • w) (t : CMType H ⊕ CMType H) (e : 𝔐.Li) (he : e ∈ 𝔐.Vgen t)
    (hne : w e ≠ 0) (a : 𝓞 E) : 𝔐.emb t (H.bar a) = σ a := by sorry
