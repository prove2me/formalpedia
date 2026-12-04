-- Prove2me | Theorems.hex_44.hex_9a.Thm_period_ring_base_BaseB_toBot_one
-- name    : period_ring_base.BaseB.toBot_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:22:48.886649+00:00
-- url     : https://prove2.me/theorems/449a54e1-c169-5983-b1a7-a02717780ddb
-- title:
--   Base B: to Bot one
-- statement:
--   The Base B construction uses the to Bot one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L16-L16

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

theorem period_ring_base.BaseB.toBot_one : toBot (1 : GQ l) = 1 := by sorry
