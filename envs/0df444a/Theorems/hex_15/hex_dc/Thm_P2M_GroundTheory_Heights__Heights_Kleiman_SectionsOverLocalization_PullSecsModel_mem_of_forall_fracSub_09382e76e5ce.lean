-- Prove2me | Theorems.hex_15.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_of_forall_fracSub_09382e76e5ce
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_of_forall_fracSub_09382e76e5ce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:55:52.31293+00:00
-- url     : https://prove2.me/theorems/15dc4d3c-c491-5eb3-891a-1109b5a27941
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model mem of forall frac Sub 09382e76e5ce: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model mem of forall frac Sub 09382e76e5ce construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model mem of forall frac Sub 09382e76e5ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L24-L39

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_of_forall_fracSub_09382e76e5ce (A : Subalgebra S Ω) (a : Ω)
    (h : ∀ (P : Ideal A) [P.IsPrime], a ∈ fracSub A P) : a ∈ A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PullSecsModel».«mem_of_forall_fracSub» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_of_forall_fracSub_09382e76e5ce
