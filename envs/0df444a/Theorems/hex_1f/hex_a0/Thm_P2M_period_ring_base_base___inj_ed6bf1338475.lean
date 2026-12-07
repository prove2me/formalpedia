-- Prove2me | Theorems.hex_1f.hex_a0.Thm_P2M_period_ring_base_base___inj_ed6bf1338475
-- name    : P2M_period_ring_base_base___inj_ed6bf1338475
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:02:01.842604+00:00
-- url     : https://prove2.me/theorems/1fa02ad2-f17e-5a60-a958-c853fb8807a2
-- title:
--   P2 M period ring base base   inj ed6bf1338475: P2 M period ring base base   inj ed6bf1338475
-- statement:
--   The P2 M period ring base base   inj ed6bf1338475 construction uses the P2 M period ring base base   inj ed6bf1338475 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L35-L36

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Definitions.hex_44.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_FixedBaseSurjectivity_GaloisPeriodCyclotomic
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

theorem P2M_period_ring_base_base___inj_ed6bf1338475 (l : ℕ) [Fact l.Prime] : Function.Injective (ι l) := by sorry

alias «period_ring_base».«base_ι_inj» := P2M_period_ring_base_base___inj_ed6bf1338475
