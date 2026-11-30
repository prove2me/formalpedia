-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.ringEquiv_mem_dInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:23.898175+00:00
-- url     : https://prove2.me/submissions/0c175016-0bae-4eea-bd9c-355a8409f244

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_e0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmExtensionConjMemInverseDifferentIdealPow
import Theorems.hex_71.hex_9b.Thm_GlobalTheory_SnMass_VolN_ringEquiv_mem_dual
import Theorems.hex_9d.hex_45.Thm_GlobalTheory_SnMass_VolN_ringEquiv_mem_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.SnMass.VolN
theorem _root_.solution (e : E ≃+* E) (j : ℕ) (x : E) (hx : x ∈ dInv E j) : e x ∈ dInv E j := by
  have hd : ((differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E))⁻¹ =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E) := by
    rw [coeIdeal_differentIdeal ℤ ℚ E (𝓞 E), inv_inv]
  rw [dInv, hd, ← FractionalIdeal.mem_coe, FractionalIdeal.coe_pow] at hx ⊢
  exact ringEquiv_mem_pow e _ (fun y hy => ringEquiv_mem_dual e hy) j x hx
end GlobalTheory.SnMass.VolN
