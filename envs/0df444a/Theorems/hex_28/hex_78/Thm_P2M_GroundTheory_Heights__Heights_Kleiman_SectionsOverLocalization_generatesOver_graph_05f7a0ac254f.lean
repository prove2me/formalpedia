-- Prove2me | Theorems.hex_28.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_graph_05f7a0ac254f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_graph_05f7a0ac254f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:03.688903+00:00
-- url     : https://prove2.me/theorems/287820cb-c7fe-5a82-890b-41743ce6f185
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over graph 05f7a0ac254f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over graph 05
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over graph 05f7a0ac254f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization generates Over graph 05f7a0ac254f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L222-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L222-L249

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_graph_05f7a0ac254f (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s)
    (D : Kleiman.AmpleData S x Q) : GeneratesOver S (graphVec x s) (D.m • graphDeg n) D.h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«generatesOver_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_graph_05f7a0ac254f
