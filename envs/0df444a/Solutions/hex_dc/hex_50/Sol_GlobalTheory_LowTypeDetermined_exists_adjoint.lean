-- Prove2me | solution 1 for GlobalTheory.LowTypeDetermined.exists_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:23:49.445559+00:00
-- url     : https://prove2.me/submissions/a93a15a6-2dcd-45a4-969b-3bc271cda18d

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Theorems.hex_41.hex_14.Thm_GlobalTheory_LowTypeDetermined_word_mem
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_LowTypeDetermined_inner_dRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.LowTypeDetermined
theorem _root_.solution (hG : IsUnit G) (hρ : IsURepOn (Formalism.QuantumDeterminants.UH G) ρ) (l : List (Matrix (Fin n) (Fin n) ℂ))
    (hl : ∀ X ∈ l, X ∈ lie G) : ∀ y ∈ smooth G ρ, ∃ y' : H, ∀ v ∈ smooth G ρ,
      ⟪y, l.foldr (dRep ρ) v⟫_ℂ = ⟪y', v⟫_ℂ := by
  induction l with
  | nil => exact fun y _ => ⟨y, fun _ _ => rfl⟩
  | cons X l ih =>
    intro y hy
    have hX := hl X List.mem_cons_self
    have hl' := fun Y hY => hl Y (List.mem_cons_of_mem _ hY)
    obtain ⟨y', h⟩ := ih hl' _ (dRep_mem hG hρ hy hX)
    refine ⟨-y', fun v hv => ?_⟩
    rw [List.foldr_cons, inner_dRep hG hρ hy (word_mem hG hρ l hl' hv) hX, h v hv, inner_neg_left]
end GlobalTheory.LowTypeDetermined
