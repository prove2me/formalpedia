-- Prove2me | Theorems.hex_3d.hex_a8.Thm_P2M_period_ring_base_BaseB__C_coe_cc11db00fe57
-- name    : P2M_period_ring_base_BaseB__C_coe_cc11db00fe57
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:22:48.897466+00:00
-- url     : https://prove2.me/theorems/3da867b2-f6ac-5fa9-ac88-e698e0a78391
-- title:
--   P2 M period ring base Base B  C coe cc11db00fe57: P2 M period ring base Base B  C coe cc11db00fe57
-- statement:
--   The P2 M period ring base Base B  C coe cc11db00fe57 construction uses the P2 M period ring base Base B  C coe cc11db00fe57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/BaseThetaVanishing/BaseThZero.lean#L43-L46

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

theorem P2M_period_ring_base_BaseB__C_coe_cc11db00fe57 (g : GQ l) (y : PadicAlgCl l) : σC g (y : ℂ_[l]) = ((g y : PadicAlgCl l) : ℂ_[l]) := by sorry

alias «period_ring_base».«BaseB».«σC_coe» := P2M_period_ring_base_BaseB__C_coe_cc11db00fe57
