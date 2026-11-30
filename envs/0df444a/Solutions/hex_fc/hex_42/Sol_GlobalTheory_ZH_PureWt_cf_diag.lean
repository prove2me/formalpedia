-- Prove2me | solution 1 for GlobalTheory.ZH.PureWt.cf_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:48:32.124101+00:00
-- url     : https://prove2.me/submissions/0166036d-422e-45c7-85b7-da5ff15b1d7d

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasTorusWeightIffTorusEquivariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PureWt
namespace GlobalTheory.ZH.PureWt
theorem _root_.solution {A R X : Type} [CommRing A] [CommRing R] [AddCommGroup X]
    {f : A →+* R} {m : Multiplicative X →* R}
    (hb : Function.Bijective (AddMonoidAlgebra.liftNCRingHom f m (fun _ _ => Commute.all _ _)))
    (σ : R →+ R) (κ : X → A)
    (hσ : ∀ b ψ, σ (f b * m (Multiplicative.ofAdd ψ)) = f (κ ψ) * (f b * m (Multiplicative.ofAdd ψ)))
    (χ : X) (s : R) : WtPart.cf hb χ (σ s) = κ χ * WtPart.cf hb χ s := by
  obtain ⟨a, rfl⟩ := hb.2 s
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, WtPart.cf_zero, mul_zero]
  | add x y hx hy => simp only [map_add, WtPart.cf_add, mul_add, hx, hy]
  | single ψ b =>
    rw [AddMonoidAlgebra.liftNCRingHom_single, hσ, ← _root_.mul_assoc, ← map_mul, WtPart.cf_mono,
      WtPart.cf_mono]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
end GlobalTheory.ZH.PureWt
