-- Prove2me | solution 1 for period_ring_base.BaseC.map_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:16:44.949514+00:00
-- url     : https://prove2.me/submissions/a2516b80-20a5-4162-b2b7-936f5dd0c78f

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_33.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_AinfPlusInjectivity_ABInjective
import Theorems.hex_1e.hex_41.Thm_period_ring_base_BaseC_inv_uniq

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
theorem _root_.solution (f : B l →+* B l) : f (u l) = u l := by
  refine inv_uniq (c := (l : B l)) ?_ u_mul
  rw [← map_natCast f l, ← map_mul, u_mul, map_one]
end period_ring_base.BaseC
