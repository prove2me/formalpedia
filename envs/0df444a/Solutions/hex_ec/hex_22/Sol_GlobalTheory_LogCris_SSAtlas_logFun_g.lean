-- Prove2me | solution 1 for GlobalTheory.LogCris.SSAtlas.logFun_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:57:35.130845+00:00
-- url     : https://prove2.me/submissions/07f907a0-12c4-431d-b405-291535dda0a7

import Mathlib
import Definitions.hex_71.hex_76.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSSFun
import Definitions.hex_a7.hex_14.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistableModel
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.LogCris
variable {O : Type} [CommRing O]
open GlobalTheory.LogCris.SSAtlas
variable {ϖ : O} {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {ι A : Type} [Fintype ι]
  {k : Type} [CommRing k] (κ : O →+* k)
namespace GlobalTheory.LogCris.SSAtlas
theorem _root_.solution (C : SSAtlas ϖ X q ι A) (α β : A) (i : ι) {B : CommRingCat.{0}} (y : PtOver X q κ B)
    (h : ⊤ ≤ y.1.2 ⁻¹ᵁ (C.U α ⊓ C.U β)) :
    ((C.logFun κ).g α β i (B := B) y : B) = GlobalTheory.Cris.evalAt y.1.2 (C.U α ⊓ C.U β) h (C.G α β i) := by
  classical
  change ((if h : ⊤ ≤ y.1.2 ⁻¹ᵁ (C.U α ⊓ C.U β) then
      Units.map (GlobalTheory.Cris.evalAt (B := B) y.1.2 (C.U α ⊓ C.U β) h : Γ(X, C.U α ⊓ C.U β) →* B) (C.G α β i)
      else 1 : Bˣ) : B) = _
  rw [dif_pos h]
  rfl
end GlobalTheory.LogCris.SSAtlas
