-- Prove2me | solution 1 for GlobalTheory.StdReps.mulVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:25:59.620165+00:00
-- url     : https://prove2.me/submissions/03957e76-946a-46f4-903b-ccbbbaac929a

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
import Definitions.hex_d6.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StandardDeterminantUnit
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Theorems.hex_d4.hex_23.Thm_GlobalTheory_StdReps_intAt_sum
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.StdReps
open Formalism.L2.Col Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.StdReps
theorem _root_.solution [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {M : Matrix (Fin n) (Fin n) E} (hM : ∀ i j, IntAt P (M i j))
    {x : Sp E n} (hx : x ∈ stdAt E n P) : M *ᵥ x ∈ stdAt E n P := by
  unfold stdAt at hx ⊢
  rw [mem_localization_standardLattice] at hx ⊢
  intro i
  exact intAt_sum Finset.univ (fun j => M i j * x j) fun j _ => (hM i j).mul (hx j)
end GlobalTheory.StdReps
