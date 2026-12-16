-- Prove2me | solution 1 for GlobalTheory.TorRef.traitOrd_of_traitOrdPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:18:53.562781+00:00
-- url     : https://prove2.me/submissions/bae12977-a634-4473-ad16-6f187765d3fb

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt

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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.TorRef
theorem _root_.solution {φ : InvFun (𝓞 E)} {Z : Model Xo c β} {U : Z.X.Opens} {f : Γ(Z.X, U)}
    (h : ∀ x ∈ U, TraitOrdPt φ Z U f x) : TraitOrd φ Z U f :=
  fun W _ _ _ hW ϖ hϖ χ t m P hχ be hbe hmon hU => h _ hU W hW ϖ hϖ χ t m P hχ be hbe hmon hU rfl
end GlobalTheory.TorRef
