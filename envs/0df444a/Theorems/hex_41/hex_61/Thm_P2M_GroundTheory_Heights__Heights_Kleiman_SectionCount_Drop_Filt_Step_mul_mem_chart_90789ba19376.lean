-- Prove2me | Theorems.hex_41.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_chart_90789ba19376
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_chart_90789ba19376
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:17:29.559544+00:00
-- url     : https://prove2.me/theorems/41614500-f3ac-43ca-95b0-d79dfbad1e65
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem chart 90789ba19376: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem chart 90789ba19376
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem chart 90789ba19376 construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt Step mul mem chart 90789ba19376 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L178-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFiltStep.lean#L178-L193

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_chart_90789ba19376 {J₁ pp : Ideal (Poly S N)} {g : Poly S N} {e : ℕ}
    (hpp : ∀ f, f ∈ pp ↔ f * g ∈ J₁) (hg : g.IsHomogeneous e) (I : Chart x) {i : Fin (N + 1)}
    (hi : i ∈ I.1) (Qi : Submodule (chartRing S x I) Ω) {y : Ω}
    (hy : y ∈ idealMod pp I * (twistMod S x (-(e : ℤ)) I * Qi)) :
    aeval x g * y ∈ idealMod J₁ I * Qi := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«Step».«mul_mem_chart» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_chart_90789ba19376
