-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.th_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:29:31.750473+00:00
-- url     : https://prove2.me/submissions/79c07e44-dabb-4025-89ed-6b5744a62067

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (x : Formalism.Per6.BdRp l) : period_ring_base.th l (algebraMap (Formalism.Per6.BdRp l) (Formalism.Per6.BdR l) x) = Formalism.Per6.θD l x := by
  have h : algebraMap (Formalism.Per6.BdRp l) (Formalism.Per6.BdR l) x ∈ period_ring_base.Plus l := ⟨x, rfl⟩
  rw [period_ring_base.th, dif_pos h]
  exact congrArg _ (IsFractionRing.injective (Formalism.Per6.BdRp l) (Formalism.Per6.BdR l) (RingHom.mem_range.1 h).choose_spec)
end CrystallineSemistableComparison.HT
