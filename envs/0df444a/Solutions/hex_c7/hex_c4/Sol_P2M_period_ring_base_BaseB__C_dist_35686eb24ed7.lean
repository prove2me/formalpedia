-- Prove2me | solution 1 for P2M_period_ring_base_BaseB__C_dist_35686eb24ed7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:21:16.708578+00:00
-- url     : https://prove2.me/submissions/1bb5f450-7b7e-4e0e-8167-b9e95eed42a5

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_df.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_BaseThetaVanishing_BaseThZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
open Topology Filter
open period_ring_base.BaseB
variable {l : ℕ} [Fact l.Prime]
namespace period_ring_base.BaseB
theorem _root_.solution (g : GQ l) (x y : ℂ_[l]) : dist (σC g x) (σC g y) = dist x y :=
  (isometry_smul_gal (toBot g)).dist_eq x y
end period_ring_base.BaseB
