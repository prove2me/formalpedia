-- Prove2me | solution 1 for GlobalTheory.TorRef.StepCheck.hasCones_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:11:35.137537+00:00
-- url     : https://prove2.me/submissions/209f71cc-f50a-44f4-8c69-e7c14a2fa144

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.StepCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
variable {H} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.TorRef.StepCheck
theorem _root_.solution {Cn Cn' : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ),
      (Fin m → LinearMap.BilinForm ℤ X) → Prop}
    (h : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] m γ, Cn X m γ → Cn' X m γ)
    {Z : Model Xo c β} (hZ : HasCones Cn Z) : HasCones Cn' Z := fun z => by
  obtain ⟨R, _, _, _, ξ, t, μ, P, m, γ, h1, h2, h3, h4, h5, h6, h7⟩ := hZ z
  exact ⟨R, _, _, _, ξ, t, μ, P, m, γ, h1, h2, h3, h4, h5, h _ _ _ h6, h7⟩
end GlobalTheory.TorRef.StepCheck
