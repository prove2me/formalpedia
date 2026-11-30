-- Prove2me | Theorems.hex_40.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_sum_mul_sum_cb50ea55f4a2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_sum_mul_sum_cb50ea55f4a2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:19:49.330511+00:00
-- url     : https://prove2.me/theorems/40b06302-dffc-5688-8a30-45d59b62f540
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse sum mul sum cb50ea55f4a2: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse sum mul sum cb50ea55f4a2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse sum mul sum cb50ea55f4a2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse sum mul sum cb50ea55f4a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L223-L227

import Mathlib
import Definitions.hex_1f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageInverse
import Definitions.hex_19.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageInverse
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageInverse
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_sum_mul_sum_cb50ea55f4a2 {α β γ : Type*} [Fintype β] [Fintype γ] {S : Type*} [CommRing S] (N : Matrix α β ℤ)
    (M : Matrix β γ ℤ) (w : γ → S) (i : α) :
    ∑ j, (N i j : S) * ∑ l, (M j l : S) * w l = ∑ l, ((N * M) i l : S) * w l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«sum_mul_sum» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_sum_mul_sum_cb50ea55f4a2
