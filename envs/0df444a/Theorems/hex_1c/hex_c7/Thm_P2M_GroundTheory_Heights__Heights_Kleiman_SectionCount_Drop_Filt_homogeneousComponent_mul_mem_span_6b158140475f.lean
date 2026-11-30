-- Prove2me | Theorems.hex_1c.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_homogeneousComponent_mul_mem_span_6b158140475f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_homogeneousComponent_mul_mem_span_6b158140475f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:29:49.833191+00:00
-- url     : https://prove2.me/theorems/1cc7140e-a4bc-4257-bbbf-f6bc0eccc498
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt homogeneous Component mul mem span 6b158140475f: P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt homogeneous Com
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt homogeneous Component mul mem span 6b158140475f construction uses the P2 M Ground Theory Heights  Heights Kleiman Section Count Drop Filt homogeneous Component mul mem span 6b158140475f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L26-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountDropFilt.lean#L26-L35

import Mathlib
import Definitions.hex_82.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltSt
import Definitions.hex_7e.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltKernelSt
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_63.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltFiniteSt
import Definitions.hex_a5.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationExists
import Definitions.hex_32.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSubvarDrop
import Definitions.hex_ff.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_QuotGraded
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_67.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFilt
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
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt
variable {S : Type u} [CommRing S] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_homogeneousComponent_mul_mem_span_6b158140475f {g : Poly S N} {e : ℕ} (hg : g.IsHomogeneous e)
    (r : Poly S N) (d : ℕ) : homogeneousComponent d (r * g) ∈ Ideal.span {g} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionCount».«Drop».«Filt».«homogeneousComponent_mul_mem_span» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_homogeneousComponent_mul_mem_span_6b158140475f
