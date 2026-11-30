-- Prove2me | Theorems.hex_28.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_idealMod_sup_span_le_382962ee1235
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_idealMod_sup_span_le_382962ee1235
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:08.608978+00:00
-- url     : https://prove2.me/theorems/2861a0a9-d682-5cd5-91a8-e9025122be0b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step ideal Mod sup span le 382962ee1235: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step ideal Mod sup span
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step ideal Mod sup span le 382962ee1235 construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step ideal Mod sup span le 382962ee1235 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L38-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L38-L68

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_idealMod_sup_span_le_382962ee1235 {J₁ : Ideal (Poly S N)}
    (hJ : ∀ f ∈ J₁, ∀ d : ℕ, homogeneousComponent d f ∈ J₁) {g : Poly S N} {e : ℕ}
    (hg : g.IsHomogeneous e) (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) :
    idealMod (J₁ ⊔ Ideal.span {g}) I ≤
      idealMod J₁ I ⊔ Submodule.span (chartRing S x I) {aeval x g / x i ^ e} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«idealMod_sup_span_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_idealMod_sup_span_le_382962ee1235
