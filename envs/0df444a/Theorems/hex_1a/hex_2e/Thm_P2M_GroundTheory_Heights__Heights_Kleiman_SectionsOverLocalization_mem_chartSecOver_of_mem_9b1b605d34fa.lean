-- Prove2me | Theorems.hex_1a.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartSecOver_of_mem_9b1b605d34fa
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartSecOver_of_mem_9b1b605d34fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:27:39.848656+00:00
-- url     : https://prove2.me/theorems/1a2e3297-c0c0-5e2d-abb2-0bda90209ebb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Sec Over of mem 9b1b605d34fa: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Sec Over
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Sec Over of mem 9b1b605d34fa construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem chart Sec Over of mem 9b1b605d34fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartSecOverOfMem.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemChartSecOverOfMem.lean#L27-L30

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_53.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartSecOverOfMem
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
variable (S : Type) [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartSecOver_of_mem_9b1b605d34fa (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1)) (δ : K → ℤ)
    (I : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) {t : Ω} (ht : t ∈ secOver S y δ) :
    t ∈ chartSecOver S y k₀ e δ I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_chartSecOver_of_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartSecOver_of_mem_9b1b605d34fa
