-- Prove2me | solution 1 for GlobalTheory.SUWt.Kset_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:12:50.264875+00:00
-- url     : https://prove2.me/submissions/ee930775-7f45-4a64-a93c-51f9ea1700b3

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
import Theorems.hex_bf.hex_3e.Thm_GlobalTheory_SUWt_star_mul_self_of_norm
import Theorems.hex_77.hex_31.Thm_GlobalTheory_SUWt_norm_det_of_Kset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
namespace GlobalTheory.SUWt
theorem _root_.solution (hn : 1 ≤ n) (ε : Fin n → Bool) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ g ∈ KS ε, k = z • g := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq k.det (show 0 < n by omega)
  have hzn : ‖z‖ = 1 := by
    have : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_det_of_Kset hk]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; exact zero_ne_one hzn
  refine ⟨z, hzn, z⁻¹ • k, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · have hu := hk.1
    rw [Matrix.mem_unitaryGroup_iff'] at hu ⊢
    rw [star_smul, smul_mul_smul_comm, hu, star_mul_self_of_norm (by rw [norm_inv, hzn, inv_one]), one_smul]
  · rw [smul_mul_assoc, hk.2, mul_smul_comm]
  · rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hz, inv_mul_cancel₀]
    rw [← hz]; exact pow_ne_zero _ hz0
  · rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]
end GlobalTheory.SUWt
