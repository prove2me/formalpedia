-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.RowIso.rowE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:13.435025+00:00
-- url     : https://prove2.me/submissions/80b35279-af15-4a52-ac41-0682f6baa73c

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowEmbeddingMemIntegralOrthogonalGroup
import Theorems.hex_c0.hex_52.Thm_GlobalTheory_SnMass_VolN_RowIso_form_smul_right
import Theorems.hex_7c.hex_a7.Thm_GlobalTheory_SnMass_VolN_RowIso_rowE_mulVec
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.RowIso
variable {E : Type} [Field E] [NumberField E]
open GlobalTheory.SnMass.FrameDual
namespace GlobalTheory.SnMass.VolN.RowIso
theorem _root_.solution {σ : E →+* E} (hσ : ∀ x, σ (σ x) = x) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    {Λ : Submodule (𝓞 E) (Fin n → E)} (hΛ : GlobalTheory.SgGlob.SelfDual σ J Λ) {𝔞 : FractionalIdeal (𝓞 E)⁰ E}
    (h0 : 𝔞 ≠ 0) (hs : Stab σ 𝔞) {e y : Fin n → E} {t : E} (he : ∀ c ∈ 𝔞, c • e ∈ Λ)
    (hy : ∀ c ∈ 𝔞⁻¹, c • y ∈ Λ) (ht : t ∈ 𝔞 * 𝔞) {v : Fin n → E} (hv : v ∈ Λ) :
    rowE σ J e y t *ᵥ v ∈ Λ := by
  have hO : ∀ w ∈ Λ, form σ J v w ∈ (algebraMap (𝓞 E) E).range := (hΛ.2 v).1 hv
  have hα : form σ J v e ∈ 𝔞⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff h0]
    intro z hz
    have := hO _ (he _ (hs z hz))
    rw [form_smul_right, hσ, mul_comm] at this
    obtain ⟨d, hd⟩ := this
    exact (FractionalIdeal.mem_one_iff _).2 ⟨d, hd⟩
  have hβ : form σ J v y ∈ 𝔞 := by
    have h0' : 𝔞⁻¹ ≠ 0 := inv_ne_zero h0
    rw [← inv_inv 𝔞, FractionalIdeal.mem_inv_iff h0']
    intro z hz
    have := hO _ (hy _ (Stab.inv hσ hs h0 z hz))
    rw [form_smul_right, hσ, mul_comm] at this
    obtain ⟨d, hd⟩ := this
    exact (FractionalIdeal.mem_one_iff _).2 ⟨d, hd⟩
  have hγ : t * form σ J v e ∈ 𝔞 := by
    have := FractionalIdeal.mul_mem_mul ht hα
    rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one] at this
  have hvec : rowE σ J e y t *ᵥ v =
      v + form σ J v e • y + (t * form σ J v e) • e - form σ J v y • e := by
    rw [rowE_mulVec, smul_add, smul_smul, mul_comm (form σ J v e) t, add_assoc]
  rw [hvec]
  exact Λ.sub_mem (Λ.add_mem (Λ.add_mem hv (hy _ hα)) (he _ hγ)) (he _ hβ)
end GlobalTheory.SnMass.VolN.RowIso
