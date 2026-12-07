-- Prove2me | solution 1 for P2M_period_ring_base_base_____2068d16ca0c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:53.971498+00:00
-- url     : https://prove2.me/submissions/77f1c5bb-c01d-4197-a442-f50c0f3f4a60

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
import Theorems.hex_bb.hex_bd.Thm_P2M_GlobalTheory_MemLoc_ActLaws__B__B_389b3f67eaf6
import Theorems.hex_2b.hex_be.Thm_P2M_PositivityTheory_LocInh__B__B_bfebaffccc69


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
open BaseA
namespace period_ring_base
theorem _root_.solution (l : ℕ) [Fact l.Prime] : ∀ (g : GQ l) x, φ l (σB g x) = σB g (φ l x) :=
  fun g x => PositivityTheory.LocInh.φB_σB g x
end period_ring_base
