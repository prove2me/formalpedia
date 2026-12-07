-- Prove2me | solution 1 for P2M_period_ring_base_BaseC___aB_6686263a62a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:48.132375+00:00
-- url     : https://prove2.me/submissions/a45da517-4935-47cf-a5b1-b474f3fe177a

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Theorems.hex_45.hex_25.Thm_period_ring_base_BaseC_aB_ainfMap
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_5d.hex_2b.Thm_PositivityTheory_LocInh_aB_act
import Theorems.hex_f3.hex_29.Thm_PositivityTheory_LocInh_ainfMap_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open period_ring_base.BaseC
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseC
theorem _root_.solution (g : GQ l) (a : AInf ℂ_[l] l) : ∃ a' : AInf ℂ_[l] l, σB g (aB l a) = aB l a' := by
  obtain ⟨b, rfl⟩ := PositivityTheory.LocInh.ainfMap_surjective (l := l) a
  refine ⟨ainfMap l (WittVector.map (PositivityTheory.LocInh.galT g) b), ?_⟩
  rw [aB_ainfMap, aB_ainfMap]
  exact (PositivityTheory.LocInh.aB_act g b).symm
end period_ring_base.BaseC
