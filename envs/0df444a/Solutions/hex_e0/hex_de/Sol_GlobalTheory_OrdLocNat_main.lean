-- Prove2me | solution 1 for GlobalTheory.OrdLocNat.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:35:50.673456+00:00
-- url     : https://prove2.me/submissions/eba4b8d9-373c-47a0-b97b-25214752b0eb

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_3b.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryIdealSaturatorsMapAlgHom
import Theorems.hex_13.hex_58.Thm_GlobalTheory_OrdLocNat_dd_push
import Theorems.hex_40.hex_59.Thm_GlobalTheory_OrdLocNat_del_push
import Theorems.hex_6e.hex_e5.Thm_GlobalTheory_OrdLocNat_ordIdeal_push

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLocNat
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O)
  {C C' : Type} [CommRing C] [Algebra O C] [CommRing C'] [Algebra O C'] (f : C →ₐ[O] C') (r : GQ l →* GG 3 C)
namespace GlobalTheory.OrdLocNat
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (D : Dat3 l O) {C C' : Type} [CommRing C] [Algebra O C] [CommRing C'] [Algebra O C'] (f : C →ₐ[O] C') (r : GQ l →* GG 3 C), (GlobalTheory.OrdLoc.ordIdeal D r).map (f : C →+* C') = GlobalTheory.OrdLoc.ordIdeal D (push f r) ∧ (∀ a, f (GlobalTheory.OrdLoc.dd D r a) = GlobalTheory.OrdLoc.dd D (push f r) a) ∧ f (GlobalTheory.OrdLoc.del D r) = GlobalTheory.OrdLoc.del D (push f r) :=
  by intro l _ O _ _ _ D C C' _ _ _ _ f r; exact ⟨GlobalTheory.OrdLocNat.ordIdeal_push D f r, GlobalTheory.OrdLocNat.dd_push D f r, GlobalTheory.OrdLocNat.del_push D f r⟩
end GlobalTheory.OrdLocNat
