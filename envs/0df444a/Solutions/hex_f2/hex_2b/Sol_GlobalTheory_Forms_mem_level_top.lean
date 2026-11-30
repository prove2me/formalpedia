-- Prove2me | solution 1 for GlobalTheory.Forms.mem_level_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:13.611131+00:00
-- url     : https://prove2.me/submissions/ff58335e-f9fe-4be9-ace2-b270e3e6e062

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']
namespace GlobalTheory.Forms
theorem _root_.solution {M : ℤ} {b : Bil Y ℤ} : b ∈ level M ⊤ ↔ ∀ y y', M ∣ b y y' := by
  constructor
  · rintro ⟨c, -, rfl⟩ y y'
    exact ⟨c y y', rfl⟩
  · intro h
    rcases eq_or_ne M 0 with rfl | hM
    · exact ⟨0, trivial, by ext y y'; exact (zero_dvd_iff.1 (h y y')).symm⟩
    · refine ⟨LinearMap.mk₂ ℤ (fun y y' => b y y' / M) (fun y z y' => ?_) (fun n y y' => ?_)
        (fun y y' z => ?_) (fun n y y' => ?_), trivial, ?_⟩
      · rw [map_add, LinearMap.add_apply, Int.add_ediv_of_dvd_left (h y y')]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Int.mul_ediv_assoc _ (h y y')]
      · rw [map_add, Int.add_ediv_of_dvd_left (h y y')]
      · rw [map_smul, smul_eq_mul, smul_eq_mul, Int.mul_ediv_assoc _ (h y y')]
      · ext y y'
        exact Int.mul_ediv_cancel' (h y y')
end GlobalTheory.Forms
