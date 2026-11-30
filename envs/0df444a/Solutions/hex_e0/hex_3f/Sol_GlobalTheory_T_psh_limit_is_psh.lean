-- Prove2me | solution 1 for GlobalTheory.T.psh_limit_is_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:30:25.343132+00:00
-- url     : https://prove2.me/submissions/01432c97-25a4-4e45-ba0f-ffde70c80382

import Mathlib
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPsh
import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_46.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshLimitIsPshStatement
import Theorems.hex_a1.hex_de.Thm_GlobalTheory_isPsh_of_tendsto_of_locally_bounded_above


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : ℕ) (U : Set (Fin D → ℂ)) (φ : (Fin D → ℂ) → ℝ) (ψ : ℕ → (Fin D → ℂ) → ℝ) (V : ℕ → Set (Fin D → ℂ)), IsOpen U → UpperSemicontinuousOn φ U → (∀ n, ReciprocityTheory.AnForm.A.IsPsh (V n) (ψ n)) → (∀ K : Set (Fin D → ℂ), IsCompact K → K ⊆ U → ∃ N : ℕ, ∃ M : ℝ, ∀ n, N ≤ n → K ⊆ V n ∧ ∀ z ∈ K, ψ n z ≤ M) → (∀ z ∈ U, Filter.Tendsto (fun n => ψ n z) Filter.atTop (nhds (φ z))) → ReciprocityTheory.AnForm.A.IsPsh U φ := by
  first | exact @GlobalTheory.isPsh_of_tendsto_of_locally_bounded_above | exact GlobalTheory.isPsh_of_tendsto_of_locally_bounded_above | (intros; apply GlobalTheory.isPsh_of_tendsto_of_locally_bounded_above <;> assumption)
end _root_.GlobalTheory.T
