-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.tensP_map_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:24:54.83944+00:00
-- url     : https://prove2.me/submissions/669de92b-cdbb-4c02-bc03-3c574b7e1af6

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution {ι : Type} [DecidableEq ι] (A B : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R))
    {U V : Scheme.{0}ᵒᵖ} (g : U ⟶ V) (i : ι) (a : (A i).obj U) (b : (B i).obj U) :
    ((tensP A B).map g).hom (DirectSum.of (fun i => (A i).obj U ⊗[ULift.{1} R] (B i).obj U) i (a ⊗ₜ b)) =
      DirectSum.of (fun i => (A i).obj V ⊗[ULift.{1} R] (B i).obj V) i (((A i).map g).hom a ⊗ₜ ((B i).map g).hom b) := by
  exact (DirectSum.lmap_of (fun i => TensorProduct.map ((A i).map g).hom ((B i).map g).hom) i (a ⊗ₜ b)).trans
    (by rw [TensorProduct.map_tmul])
end GlobalTheory.EtC.FlatTens
