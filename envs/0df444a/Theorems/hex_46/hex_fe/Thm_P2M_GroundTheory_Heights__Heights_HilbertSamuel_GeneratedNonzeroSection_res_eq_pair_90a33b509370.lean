-- Prove2me | Theorems.hex_46.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_pair_90a33b509370
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_pair_90a33b509370
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:25:32.544011+00:00
-- url     : https://prove2.me/theorems/46feace6-9ca6-4e53-a002-3b241b4aa301
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq pair 90a33b509370: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq pair 90a33b50
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq pair 90a33b509370 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Nonzero Section res eq pair 90a33b509370 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L103-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedNonzeroSection.lean#L103-L135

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
variable {S : Type} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_pair_90a33b509370 {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] (c : ∀ k, ι k) (k₀ : K) (b : ι k₀)
    (hb : b ≠ c k₀) {f : KH.CechC S ι M 0} (h0 : KH.cechD S ι M 0 f = 0) :
    KH.cellRes S M (chartCell c).1 (pairCell c k₀ b hb).1 (f (chartCell c)) =
      KH.cellRes S M (chartCell (Function.update c k₀ b)).1 (pairCell c k₀ b hb).1
        (f (chartCell (Function.update c k₀ b))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedNonzeroSection».«res_eq_pair» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedNonzeroSection_res_eq_pair_90a33b509370
