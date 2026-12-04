-- Prove2me | Theorems.hex_46.hex_d0.Thm_P2M_GroundTheory_Global_Gamma__conj_66d01d63a3cf
-- name    : P2M_GroundTheory_Global_Gamma__conj_66d01d63a3cf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:14.76569+00:00
-- url     : https://prove2.me/theorems/46d06828-80e6-5344-9183-9cbcdef85e2f
-- title:
--   P2 M Ground Theory Global Gamma  conj 66d01d63a3cf: P2 M Ground Theory Global Gamma  conj 66d01d63a3cf
-- statement:
--   The P2 M Ground Theory Global Gamma  conj 66d01d63a3cf construction uses the P2 M Ground Theory Global Gamma  conj 66d01d63a3cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L19-L21

import Mathlib
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem P2M_GroundTheory_Global_Gamma__conj_66d01d63a3cf (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by sorry

alias «GroundTheory».«Global».«Gammaℝ_conj» := P2M_GroundTheory_Global_Gamma__conj_66d01d63a3cf
