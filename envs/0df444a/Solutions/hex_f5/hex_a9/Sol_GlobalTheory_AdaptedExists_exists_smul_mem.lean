-- Prove2me | solution 1 for GlobalTheory.AdaptedExists.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T08:38:12.732879+00:00
-- url     : https://prove2.me/submissions/cb48aa57-84bd-487e-abd7-1c70ede973d0

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.AutInhab
open GlobalTheory GlobalTheory.AdaptedExists
variable {E : Type} [Field E] {n : ℕ}
variable [NumberField E]
theorem solution {L : Submodule (𝓞 E) (Fin n → E)} {x : Fin n → E}
    (hx : x ∈ Submodule.span E (L : Set (Fin n → E))) : ∃ c : 𝓞 E, c ≠ 0 ∧ c • x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have h1 : (c * d) • x = d • (c • x) := by rw [mul_comm, mul_smul]
    have h2 : (c * d) • y = c • (d • y) := by rw [mul_smul]
    rw [smul_add, h1, h2]
    exact L.add_mem (L.smul_mem d hcx) (L.smul_mem c hdy)
  | smul e x _ hx =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) e
    refine ⟨(d : 𝓞 E) * c, mul_ne_zero (nonZeroDivisors.coe_ne_zero d) hc, ?_⟩
    have key : ((d : 𝓞 E) * c) • (e • x) = a • (c • x) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      simp only [Algebra.smul_def, map_mul]
      linear_combination (algebraMap (𝓞 E) E c * x i) * had
    rw [key]
    exact L.smul_mem a hcx
