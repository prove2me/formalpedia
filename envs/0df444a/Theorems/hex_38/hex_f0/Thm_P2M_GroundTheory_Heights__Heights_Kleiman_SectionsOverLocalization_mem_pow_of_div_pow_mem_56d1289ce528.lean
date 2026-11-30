-- Prove2me | Theorems.hex_38.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_of_div_pow_mem_56d1289ce528
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_of_div_pow_mem_56d1289ce528
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:37:04.153133+00:00
-- url     : https://prove2.me/theorems/38f02568-b4b6-5ccc-84e0-64351c079a87
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow of div pow mem 56d1289ce528: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow of div pow me
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow of div pow mem 56d1289ce528 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem pow of div pow mem 56d1289ce528 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L41-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsAmpleByFiniteMapOfFinite.lean#L41-L120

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_of_div_pow_mem_56d1289ce528 (A : Subalgebra S Ω) (Q' : Submodule A Ω) {m : ℕ} (g : Fin m → Ω)
    (hQQ : Submodule.span A (Set.range g) * Q' = 1) (k : ℕ) (t : Ω)
    (ht : ∀ j, g j ≠ 0 → t / g j ^ k ∈ Algebra.adjoin S ((A : Set Ω) ∪ Set.range fun b => g b / g j)) :
    t ∈ Submodule.span A (Set.range g) ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_pow_of_div_pow_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_of_div_pow_mem_56d1289ce528
