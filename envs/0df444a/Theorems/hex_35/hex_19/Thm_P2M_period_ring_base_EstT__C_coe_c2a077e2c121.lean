-- Prove2me | Theorems.hex_35.hex_19.Thm_P2M_period_ring_base_EstT__C_coe_c2a077e2c121
-- name    : P2M_period_ring_base_EstT__C_coe_c2a077e2c121
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T19:21:34.986712+00:00
-- url     : https://prove2.me/theorems/3519f487-9338-5351-9e6b-af64f209d225
-- title:
--   P2 M period ring base Est T  C coe c2a077e2c121: P2 M period ring base Est T  C coe c2a077e2c121
-- statement:
--   The P2 M period ring base Est T  C coe c2a077e2c121 construction uses the P2 M period ring base Est T  C coe c2a077e2c121 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/ThetaAlgebraMap/ThAlgebraMap.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/ThetaAlgebraMap/ThAlgebraMap.lean#L41-L43

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_54.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_ThetaAlgebraMap_ThAlgebraMap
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
open period_ring_base.EstT
variable {l : ℕ} [Fact l.Prime]

theorem P2M_period_ring_base_EstT__C_coe_c2a077e2c121 (g : GQ l) (y : PadicAlgCl l) : σC g (y : ℂ_[l]) = ((g y : PadicAlgCl l) : ℂ_[l]) := by sorry

alias «period_ring_base».«EstT».«σC_coe» := P2M_period_ring_base_EstT__C_coe_c2a077e2c121
