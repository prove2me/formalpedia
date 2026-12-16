-- Prove2me | solution 1 for GlobalTheory.IntFormsRank.span_inf_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T14:31:49.110725+00:00
-- url     : https://prove2.me/submissions/0c268868-ff67-4fbe-874b-2a8e06a4f457

import Mathlib
import Definitions.hex_ff.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexificationBaseChangeLinearOneTmul
import Definitions.hex_be.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroSmulMemSpan
import Definitions.hex_77.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFormsSpanInvariant
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e1.hex_c5.Thm_Formalism_LatticeBaseChangeAlt_LatticeDescentAlt_span_inf_eq
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IntFormsRank
variable {LL : Type} [Field LL] [NumberField LL] {n : ℕ}
theorem _root_.solution (T : Set (Fin n → LL)) (hT : Submodule.span LL T = ⊤) (S : Submodule LL (Fin n → LL)) :
    Submodule.span LL ((Submodule.span (𝓞 LL) T ⊓ S.restrictScalars (𝓞 LL) : Submodule (𝓞 LL) (Fin n → LL)) :
      Set (Fin n → LL)) = S := by
  classical
  have den : ∀ x ∈ Submodule.span LL T, ∃ d : 𝓞 LL, d ≠ 0 ∧ d • x ∈ Submodule.span (𝓞 LL) T := by
    intro x hx
    classical
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨d1, hd1, h1⟩ := hy
      obtain ⟨d2, hd2, h2⟩ := hz
      refine ⟨d1 * d2, mul_ne_zero hd1 hd2, ?_⟩
      rw [smul_add]
      apply Submodule.add_mem
      · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ h1
      · rw [mul_smul]; exact Submodule.smul_mem _ _ h2
    | smul a y _ hy =>
      obtain ⟨d, hd, h⟩ := hy
      obtain ⟨⟨u, w⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 LL)) a
      refine ⟨(w : 𝓞 LL) * d, mul_ne_zero (nonZeroDivisors.coe_ne_zero w) hd, ?_⟩
      have : ((w : 𝓞 LL) * d) • (a • y) = u • (d • y) := by
        rw [← algebraMap_smul LL ((w : 𝓞 LL) * d), ← algebraMap_smul LL u, ← algebraMap_smul LL d,
          smul_smul, smul_smul, map_mul]
        congr 1
        simp only at hz
        rw [← hz]; ring
      rw [this]; exact Submodule.smul_mem _ _ h
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact hx.2
  · intro x hxS
    obtain ⟨d, hd, hdx⟩ := den x (by rw [hT]; trivial)
    have hdS : d • x ∈ S := by
      rw [← algebraMap_smul LL d x]; exact S.smul_mem _ hxS
    have hmem : d • x ∈ Submodule.span LL ((Submodule.span (𝓞 LL) T ⊓ S.restrictScalars (𝓞 LL) : Submodule (𝓞 LL) (Fin n → LL)) : Set (Fin n → LL)) :=
      Submodule.subset_span ⟨hdx, hdS⟩
    have hd' : (algebraMap (𝓞 LL) LL d) ≠ 0 := by
      intro h; apply hd; exact (FaithfulSMul.algebraMap_injective (𝓞 LL) LL) (by rw [h, map_zero])
    have : x = (algebraMap (𝓞 LL) LL d)⁻¹ • (d • x) := by
      rw [← algebraMap_smul LL d x, smul_smul, inv_mul_cancel₀ hd', one_smul]
    rw [this]; exact Submodule.smul_mem _ _ hmem
