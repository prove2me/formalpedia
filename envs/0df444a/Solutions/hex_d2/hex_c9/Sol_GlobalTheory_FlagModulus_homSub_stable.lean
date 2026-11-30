-- Prove2me | solution 1 for GlobalTheory.FlagModulus.homSub_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:07:23.791691+00:00
-- url     : https://prove2.me/submissions/cf75609f-bd0a-4c17-8570-613daddf2bf1

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
import Theorems.hex_26.hex_87.Thm_GlobalTheory_FlagModulus_mem_homSub
import Theorems.hex_ef.hex_04.Thm_GlobalTheory_FlagModulus_twoSided_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}
namespace GlobalTheory.FlagModulus
theorem _root_.solution {f g : Matrix (Fin n) (Fin n) ℂ} {P Q : Submodule ℂ (Fin n → ℂ)}
    (hP : ∀ y ∈ P, g *ᵥ y ∈ P) (hQ : ∀ y ∈ Q, f *ᵥ y ∈ Q) :
    ∀ X ∈ homSub P Q, twoSided f g X ∈ homSub P Q := by
  intro X hX
  rw [mem_homSub] at hX ⊢
  refine ⟨fun y hy => ?_, fun y => ?_⟩
  · rw [twoSided_mulVec, hX.1 _ (hP y hy), Matrix.mulVec_zero]
  · rw [twoSided_mulVec]
    exact hQ _ (hX.2 _)
end GlobalTheory.FlagModulus
