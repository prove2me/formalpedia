-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.Marg.marg_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:55:26.87383+00:00
-- url     : https://prove2.me/submissions/64f2a556-9af4-4c3a-af11-4edcc0176662

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_9e.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_Loss_Marg_marg_fibre
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss Formalism.L2.GlobalTheoryTheory.Loss.Marg
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
open Classical
namespace Formalism.L2.GlobalTheoryTheory.Loss.Marg
theorem _root_.solution (φ : β → α) (hφ : Function.Injective φ) (T : α → Finset ℤ) (T' : β → Finset ℤ)
    (hT : ∀ i, T' i = T (φ i)) (F : (β → ℤ) → ℝ) :
    ∑ a ∈ Fintype.piFinset T, F (fun i => a (φ i)) = (margC φ T : ℝ) * ∑ a' ∈ Fintype.piFinset T', F a' := by
  have hm : ∀ a ∈ Fintype.piFinset T, (fun i => a (φ i)) ∈ Fintype.piFinset T' := by
    intro a ha
    rw [Fintype.mem_piFinset] at ha ⊢
    intro i; rw [hT]; exact ha _
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a' ha'
  rw [Fintype.mem_piFinset] at ha'
  have h1 : ∀ a ∈ (Fintype.piFinset T).filter (fun a => (fun i => a (φ i)) = a'),
      F (fun i => a (φ i)) = F a' := by
    intro a ha; rw [(Finset.mem_filter.1 ha).2]
  have h2 := marg_fibre φ hφ T a' (fun i => by rw [← hT]; exact ha' i)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  congr 2
end Formalism.L2.GlobalTheoryTheory.Loss.Marg
