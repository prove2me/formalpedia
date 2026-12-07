-- Prove2me | Theorems.hex_3b.hex_d5.Thm_P2M_period_ring_base_BaseA___cB_e30306a76440
-- name    : P2M_period_ring_base_BaseA___cB_e30306a76440
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:01:56.16765+00:00
-- url     : https://prove2.me/theorems/3bd520fa-2c55-51aa-86fb-d49dbe873643
-- title:
--   P2 M period ring base Base A   c B e30306a76440: P2 M period ring base Base A   c B e30306a76440
-- statement:
--   The P2 M period ring base Base A   c B e30306a76440 construction uses the P2 M period ring base Base A   c B e30306a76440 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/PeriodRingBases/FixedBaseSurjectivity/GaloisPeriodCyclotomic.lean#L29-L29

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
open period_ring_base.BaseA
variable (l : ℕ) [Fact l.Prime]

theorem P2M_period_ring_base_BaseA___cB_e30306a76440 (y : ACris.ACris ℂ_[l] l) : ι l (cB l y) = iC l y := by sorry

alias «period_ring_base».«BaseA».«ι_cB» := P2M_period_ring_base_BaseA___cB_e30306a76440
