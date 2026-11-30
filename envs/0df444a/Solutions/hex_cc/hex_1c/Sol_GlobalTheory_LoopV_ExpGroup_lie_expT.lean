-- Prove2me | solution 1 for GlobalTheory.LoopV.ExpGroup.lie_expT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:59:54.129032+00:00
-- url     : https://prove2.me/submissions/efaafe9d-81d3-46da-85ad-379abbcbe580

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_e0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExponentialUnipotentStabilizer
import Theorems.hex_b5.hex_39.Thm_GlobalTheory_LoopV_ExpGroup_strUp_iff
import Theorems.hex_ff.hex_86.Thm_GlobalTheory_LoopV_ExpGroup_expT_eq
import Theorems.hex_92.hex_d2.Thm_GlobalTheory_LoopV_ExpGroup_lie_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.ExpGroup
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.ExpGroup
theorem _root_.solution {Z x : Matrix (Fin N) (Fin N) K} (hZ : Z.det ≠ 0) (hx : x ∈ lieSub Z) :
    expT x - 1 ∈ lieSub Z := by
  have hx' : StrUp x ∧ StrLo (Z * x * Z.adjugate) := hx
  have hx1 : x ∈ fil K N 1 := strUp_iff.mp hx'.1
  rw [expT_eq hx1, show ∀ p q r : Matrix (Fin N) (Fin N) K, p + q + r - p = q + r from
    fun p q r => by abel]
  exact add_mem hx (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (lie_pow hZ hx (k + 1)))
end GlobalTheory.LoopV.ExpGroup
