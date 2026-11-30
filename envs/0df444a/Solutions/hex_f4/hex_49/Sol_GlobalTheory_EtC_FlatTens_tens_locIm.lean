-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.tens_locIm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:30:57.049784+00:00
-- url     : https://prove2.me/submissions/a1d06f35-66db-4a4c-8ad4-e4be5e1b4768

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
import Theorems.hex_ea.hex_5d.Thm_GlobalTheory_EtC_FlatTens_tensP_map_of
import Theorems.hex_56.hex_3c.Thm_GlobalTheory_EtC_FlatTens_tensMap_of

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
open TensorProduct
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution {ι : Type} {A B M N : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : ∀ i, A i ⟶ M i)
    (g : ∀ i, B i ⟶ N i)
    (hfs : ∀ i (U : Scheme.{0}) (y : (M i).obj (op U)), Loc U fun V k => ∃ x, ((f i).app (op V)).hom x = ((M i).map k.op).hom y)
    (hgs : ∀ i (U : Scheme.{0}) (y : (N i).obj (op U)), Loc U fun V k => ∃ x, ((g i).app (op V)).hom x = ((N i).map k.op).hom y)
    (U : Scheme.{0}) (x : (tensP M N).obj (op U)) : x ∈ locIm (tensMap f g) U := by
  classical
  suffices h : ∀ x' : ⨁ i, (M i).obj (op U) ⊗[ULift.{1} R] (N i).obj (op U), x' ∈ locIm (tensMap f g) U from h x
  intro x'
  induction x' using DirectSum.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | of i y =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a b =>
      refine loc_mono (fun V k h => ?_) (loc_and (hfs i U a) (hgs i U b))
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := h
      refine ⟨DirectSum.of (fun i => (A i).obj (op V) ⊗[ULift.{1} R] (B i).obj (op V)) i (a' ⊗ₜ b'), ?_⟩
      erw [tensMap_of, tensP_map_of, ha', hb']
end GlobalTheory.EtC.FlatTens
