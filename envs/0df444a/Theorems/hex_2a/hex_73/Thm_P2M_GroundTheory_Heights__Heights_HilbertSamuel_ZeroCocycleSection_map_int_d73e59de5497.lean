-- Prove2me | Theorems.hex_2a.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_map_int_d73e59de5497
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_map_int_d73e59de5497
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:13:45.8162+00:00
-- url     : https://prove2.me/theorems/2a73aafc-6a40-5db9-8350-f852f9cd0bd4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section map int d73e59de5497: P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section map int d73e59de5497
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section map int d73e59de5497 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Zero Cocycle Section map int d73e59de5497 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PZeroCocycleSection.lean#L106-L107

import Mathlib
import Definitions.hex_70.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZeroCocycleSection
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ZeroCocycleSection
set_option linter.unusedSectionVars false
open GenOnFibres
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_map_int_d73e59de5497 (f : MRing ι) : MvPolynomial.map (Int.castRingHom ℤ) f = f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ZeroCocycleSection».«map_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ZeroCocycleSection_map_int_d73e59de5497
