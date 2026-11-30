-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.projF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:09.776555+00:00
-- url     : https://prove2.me/submissions/127188ba-9e13-491e-a66a-73e5545d18b6

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Theorems.hex_dd.hex_e1.Thm_GlobalTheory_SnMass_VolN_form_mem_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d4.hex_ec.Thm_GlobalTheory_SnMass_FrameDual_Stab_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
variable {E : Type} [Field E] [NumberField E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped TensorProduct ENNReal nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.SnMass.VolN
namespace _root_.GlobalTheory.SnMass.VolN
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x)
    {Λ : Submodule (𝓞 E) (Fin n → E)}
    (hΛ : ∀ v ∈ Λ, ∀ w ∈ Λ, _root_.GlobalTheory.SgAlg.form σ J v w ∈ (algebraMap (𝓞 E) E).range) {r : ℕ}
    (𝔞 : Fin r → FractionalIdeal (𝓞 E)⁰ E) (h0 : ∀ c, 𝔞 c ≠ 0)
    (hs : ∀ c, _root_.GlobalTheory.SnMass.FrameDual.Stab σ (𝔞 c))
    (e g : Fin r → Fin n → E) (he : ∀ c, ∀ x ∈ 𝔞 c, x • e c ∈ Λ)
    (hg : ∀ c, ∀ x ∈ (𝔞 c)⁻¹, x • g c ∈ Λ)
    {v : Fin n → E} (hv : v ∈ Λ) : _root_.GlobalTheory.SnMass.VolN.projF σ J e g v ∈ Λ := by
  unfold _root_.GlobalTheory.SnMass.VolN.projF
  refine Λ.sub_mem (Λ.sub_mem hv (Λ.sum_mem fun c _ => ?_)) (Λ.sum_mem fun c _ => ?_)
  · have h := _root_.GlobalTheory.SnMass.VolN.form_mem_inv σ J hσ hΛ (inv_ne_zero (h0 c))
      (_root_.GlobalTheory.SnMass.FrameDual.Stab.inv hσ (hs c) (h0 c)) (hg c) hv
    rw [inv_inv] at h
    exact he c _ h
  · exact hg c _ (_root_.GlobalTheory.SnMass.VolN.form_mem_inv σ J hσ hΛ (h0 c) (hs c) (he c) hv)
end _root_.GlobalTheory.SnMass.VolN
end GlobalTheory.SnMass.VolN
