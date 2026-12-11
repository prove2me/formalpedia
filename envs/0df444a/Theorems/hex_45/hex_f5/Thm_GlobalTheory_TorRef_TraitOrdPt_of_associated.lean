-- Prove2me | Theorems.hex_45.hex_f5.Thm_GlobalTheory_TorRef_TraitOrdPt_of_associated
-- name    : GlobalTheory.TorRef.TraitOrdPt.of_associated
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:49:06.274821+00:00
-- url     : https://prove2.me/theorems/45f50a12-b432-5a2d-ad07-d3ae3f9ffac9
-- title:
--   Trait Ord Pt: of associated
-- statement:
--   The Trait Ord Pt construction uses the of associated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraitOrdOfTraitOrdPt.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TraitOrdOfTraitOrdPt.lean#L26-L33

import Mathlib
import Definitions.hex_7c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLinForms
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Theorems.hex_99.hex_6f.Thm_GlobalTheory_IsQuasiRegularSeq_of_associated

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

theorem GlobalTheory.TorRef.TraitOrdPt.of_associated {φ : InvFun (𝓞 E)} {Z : Model Xo c β} {U V : Z.X.Opens} {f : Γ(Z.X, U)}
    {g : Γ(Z.X, V)} {x : Z.X} (hx : x ∈ U) (hx' : x ∈ V)
    (ha : Associated ((Z.X.presheaf.germ U x hx).hom f) ((Z.X.presheaf.germ V x hx').hom g))
    (hg : TraitOrdPt φ Z V g x) : TraitOrdPt φ Z U f x := by sorry
