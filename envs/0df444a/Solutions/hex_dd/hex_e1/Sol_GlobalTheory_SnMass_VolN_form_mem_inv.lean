-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.form_mem_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:38:16.199595+00:00
-- url     : https://prove2.me/submissions/0342dd88-a7ff-48af-a7e5-b04721169522

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Theorems.hex_2c.hex_39.Thm_P2M_GlobalTheory_SnMass_VolN_form_smul_right__a01e7de500df
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
    (hΛ : ∀ v ∈ Λ, ∀ w ∈ Λ, _root_.GlobalTheory.SgAlg.form σ J v w ∈ (algebraMap (𝓞 E) E).range)
    {I : FractionalIdeal (𝓞 E)⁰ E} (h0 : I ≠ 0) (hs : _root_.GlobalTheory.SnMass.FrameDual.Stab σ I)
    {g v : Fin n → E}
    (hg : ∀ x ∈ I, x • g ∈ Λ) (hv : v ∈ Λ) : _root_.GlobalTheory.SgAlg.form σ J v g ∈ I⁻¹ := by
  rw [FractionalIdeal.mem_inv_iff h0]
  intro y hy
  have h1 := hΛ v hv _ (hg _ (hs y hy))
  rw [_root_.GlobalTheory.SnMass.VolN.form_smul_right', hσ, RingHom.mem_range] at h1
  rw [FractionalIdeal.mem_one_iff, mul_comm]
  exact h1
end _root_.GlobalTheory.SnMass.VolN
end GlobalTheory.SnMass.VolN
