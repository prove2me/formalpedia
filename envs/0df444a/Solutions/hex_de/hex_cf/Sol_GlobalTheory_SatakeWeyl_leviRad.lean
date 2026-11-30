-- Prove2me | solution 1 for GlobalTheory.SatakeWeyl.leviRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T17:39:52.769819+00:00
-- url     : https://prove2.me/submissions/90842f3e-aa96-4fd9-bc01-74f57c53ca49

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_3c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiJMulApply
import Definitions.hex_01.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLeviNormalizesUnipotentRadical
import Theorems.hex_5f.hex_7f.Thm_GlobalTheory_SatakeWeyl_levi_mul_rad_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_e1.hex_b5.Thm_GlobalTheory_SatakeWeyl_mem_KU_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.SatakeWeyl
namespace GlobalTheory.SatakeWeyl
theorem _root_.solution : LeviRad := by
  intro L _ _ σ n β hσ m hm u hu
  refine ⟨?_, fun hmu => ?_⟩
  · show ∀ i j, β j ≤ β i → mat (m * u * m⁻¹) i j = (1 : Matrix (Fin n) (Fin n) L) i j
    intro i l h
    have hmi : m⁻¹ ∈ leviU σ β := inv_mem hm
    rw [mat_mul, Matrix.mul_apply]
    have key : ∀ k, mat (m * u) i k * mat m⁻¹ k l = mat m i k * mat m⁻¹ k l := by
      intro k
      by_cases hk : β k = β l
      · rw [levi_mul_rad_apply hm hu (by rw [hk]; exact h)]
      · rw [hmi k l hk, mul_zero, mul_zero]
    simp_rw [key]
    rw [← Matrix.mul_apply, ← mat_mul, mul_inv_cancel, mat_one]
  · rw [mem_KU_iff hσ] at hmu ⊢
    intro i l
    by_cases hk : β i = β l
    · rw [← levi_mul_rad_apply hm hu (le_of_eq hk.symm)]
      exact hmu i l
    · rw [hm i l hk]
      exact zero_mem _
end GlobalTheory.SatakeWeyl
