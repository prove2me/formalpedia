-- Prove2me | Theorems.hex_42.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_eq_of_homog_93ad16ee37c5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_eq_of_homog_93ad16ee37c5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:23.461132+00:00
-- url     : https://prove2.me/theorems/42477fd9-1df2-51aa-9fd1-2f81679a7f0d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section eq of homog 93ad16ee37c5: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section eq of homog 93ad16ee
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section eq of homog 93ad16ee37c5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section eq of homog 93ad16ee37c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L437-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L437-L443

import Mathlib
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_fd.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedNonzeroSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedNonzeroSection
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_eq_of_homog_93ad16ee37c5 {f : MRingOver ℚ ι} {a b : K → ℕ} (ha : IsMultiHomog f a) (hb : IsMultiHomog f b)
    (hf : f ≠ 0) : a = b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«eq_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_eq_of_homog_93ad16ee37c5
