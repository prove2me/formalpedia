-- Prove2me | Theorems.hex_38.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ne_zero_of_isSubvar_7a95271aca36
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ne_zero_of_isSubvar_7a95271aca36
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:21.647456+00:00
-- url     : https://prove2.me/theorems/38ed526b-4445-5e32-80fb-9874a2db4a9d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists ne zero of is Subvar 7a95271aca36: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists ne zero o
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists ne zero of is Subvar 7a95271aca36 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists ne zero of is Subvar 7a95271aca36 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfIsSubvarAlt.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfIsSubvarAlt.lean#L17-L23

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_d4.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Fintype
import Definitions.hex_75.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraExtra
import Definitions.hex_09.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherExtra
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e6.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosed
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_de.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfIsSubvarAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver mIdealOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ne_zero_of_isSubvar_7a95271aca36 {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ}
    {x : Fin (N + 1) → Ω} {d : ℕ} (h : Kleiman.IsSubvar x (Kleiman.primeOf (S := F) x) d) : ∃ i, x i ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_ne_zero_of_isSubvar» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_ne_zero_of_isSubvar_7a95271aca36
