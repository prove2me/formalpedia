-- Prove2me | solution 1 for GlobalTheory.Triple.Model.toC_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:44:18.622868+00:00
-- url     : https://prove2.me/submissions/50438918-5fea-4640-b2ee-0687ca799c86

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple GlobalTheory.Triple.Model
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open scoped TensorProduct
variable {D : D7}
variable {C : CharFrame D} {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
  {i : X.Tw} {b : Bool}
namespace GlobalTheory.Triple.Model
theorem _root_.solution (ρ ρ' : Reading X i b) {x : X.O0 i} {y : ↥D.LL0} (h : ρ.toC x = embLL0 D y) :
    ρ'.toC x = embLL0 D y := by
  have e : algebraMap (X.O0 i) (FractionRing (X.O0 i)) x = embSide X i b y :=
    ρ.κ.injective (ρ.ι.injective (h.trans (ρ.read y).symm))
  change ρ'.ι (ρ'.κ (algebraMap (X.O0 i) (FractionRing (X.O0 i)) x)) = _
  rw [e, ρ'.read]
end GlobalTheory.Triple.Model
