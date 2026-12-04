-- Prove2me | solution 1 for GroundTheory.ProfCoh.norm_coeff_scaleRoots_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:34.896254+00:00
-- url     : https://prove2.me/submissions/64e2112f-b374-46bb-a7a2-dbba3e200212

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
variable {L : Type*} [NormedField L]
namespace GroundTheory.ProfCoh
theorem _root_.solution {a : L[X]} (ha : a.Monic) {M : ℝ} (hM : 1 ≤ M)
    (haM : ∀ i < a.natDegree, ‖a.coeff i‖ ≤ M) {c : L} (hc : ‖c‖ ≤ M⁻¹) (i : ℕ) :
    ‖(scaleRoots a c).coeff i‖ ≤ 1 := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hc1 : ‖c‖ ≤ 1 := hc.trans (inv_le_one_of_one_le₀ hM)
  rw [coeff_scaleRoots, norm_mul, norm_pow]
  by_cases hi : i < a.natDegree
  · have h2 : ‖c‖ ^ (a.natDegree - i) ≤ ‖c‖ := pow_le_of_le_one (norm_nonneg _) hc1 (by omega)
    have h3 : ‖a.coeff i‖ * ‖c‖ ≤ M * M⁻¹ :=
      mul_le_mul (haM i hi) hc (norm_nonneg _) hM0.le
    rw [mul_inv_cancel₀ hM0.ne'] at h3
    exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h3
  · rw [Nat.sub_eq_zero_of_le (not_lt.1 hi), pow_zero, mul_one]
    rcases (not_lt.1 hi).eq_or_lt with h | h
    · rw [← h, ha.coeff_natDegree, norm_one]
    · rw [coeff_eq_zero_of_natDegree_lt h, norm_zero]
      exact zero_le_one
end GroundTheory.ProfCoh
