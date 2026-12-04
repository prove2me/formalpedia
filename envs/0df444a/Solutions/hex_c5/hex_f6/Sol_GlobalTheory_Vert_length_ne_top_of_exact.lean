-- Prove2me | solution 1 for GlobalTheory.Vert.length_ne_top_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:03:10.364542+00:00
-- url     : https://prove2.me/submissions/fdf44d31-45d7-40b6-a633-1a4e06a1caa6

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_79.hex_4f.Thm_GlobalTheory_Vert_length_eq_range_add_range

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Vert
variable {R : Type*} [CommRing R]
namespace GlobalTheory.Vert
theorem _root_.solution {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : Function.Exact f g) (hA : Module.length R A ≠ ⊤) (hC : Module.length R C ≠ ⊤) :
    Module.length R B ≠ ⊤ := by
  rw [length_eq_range_add_range h]
  exact WithTop.add_ne_top.2
    ⟨ne_top_of_le_ne_top hA (Module.length_le_of_surjective _ f.surjective_rangeRestrict),
      ne_top_of_le_ne_top hC (Module.length_le_of_injective _ (Submodule.subtype_injective _))⟩
end GlobalTheory.Vert
