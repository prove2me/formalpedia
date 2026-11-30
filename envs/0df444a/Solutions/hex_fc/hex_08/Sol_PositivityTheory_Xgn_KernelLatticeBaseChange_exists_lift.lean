-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:27.554216+00:00
-- url     : https://prove2.me/submissions/ce5af9ef-a88d-40da-8372-99c3437bf994

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_a9.hex_18.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_bc_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]
namespace PositivityTheory.Xgn.KernelLatticeBaseChange
theorem _root_.solution {ι κ : Type} [Fintype ι] (T : (ι → Ω) →ₗ[Ω] (κ → Ω)) :
    ∃ S : (ι → C) →ₗ[C] (κ → C), ∀ v, S (bcMap Ω C ι v) = bcMap Ω C κ (T v) := by
  classical
  refine ⟨Fintype.linearCombination C fun x => bcMap Ω C κ (T (Pi.single x 1)), fun v => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ' v]
  rw [Fintype.linearCombination_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, bc_apply, algebraMap_smul]
end PositivityTheory.Xgn.KernelLatticeBaseChange
