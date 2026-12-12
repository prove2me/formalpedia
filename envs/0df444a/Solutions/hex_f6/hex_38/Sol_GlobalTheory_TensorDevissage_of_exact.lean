-- Prove2me | solution 1 for GlobalTheory.TensorDevissage.of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:04:40.20314+00:00
-- url     : https://prove2.me/submissions/ea65fcd1-e502-45a0-983c-a872ac7f6d39

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRationalInjectivity
import Theorems.hex_a3.hex_f8.Thm_GlobalTheory_TensorDevissage_comm_sq
import Theorems.hex_53.hex_be.Thm_GlobalTheory_TensorDevissage_zero_of_mem_range
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.TensorDevissage
variable {A : Type} [CommRing A] {I : Type} {B : I → Type} [∀ i, CommRing (B i)]
variable (φ : ∀ i, A →+* B i)
namespace GlobalTheory.TensorDevissage
theorem _root_.solution [∀ i, Module.Flat ℤ (B i)] {L' L L'' : Type} [AddCommGroup L'] [AddCommGroup L]
    [AddCommGroup L''] (f : L' →ₗ[ℤ] L) (g : L →ₗ[ℤ] L'') (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (h1 : JointInj φ L')
    (h3 : JointInj φ L'') : JointInj φ L := by
  intro h hh
  have h0 : LinearMap.lTensor A g h = 0 := h3 _ fun i => by rw [comm_sq, hh i, map_zero]
  obtain ⟨y, hy⟩ := (lTensor_exact A hfg hg h).mp h0
  exact zero_of_mem_range φ f hf h1 h ⟨y, hy⟩ hh
end GlobalTheory.TensorDevissage
