-- Prove2me | Theorems.hex_30.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_coordIdeal_iff_91c59b5516d7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_coordIdeal_iff_91c59b5516d7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:19:46.210366+00:00
-- url     : https://prove2.me/theorems/300dbb9a-cee5-520f-8e9f-dd48d4c19599
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem coord Ideal iff 91c59b5516d7: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem coord Ideal iff 91c5
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem coord Ideal iff 91c59b5516d7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse mem coord Ideal iff 91c59b5516d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L206-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L206-L217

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_coordIdeal_iff_91c59b5516d7 {r : ℕ} (x : Ix (Fin r) → Ω) {F : MRing (GlobalTheory (Fin r))} {e : ℕ}
    (hF : IsMultiHomog (ι := GlobalTheory (Fin r)) F (fun _ => e)) : F ∈ coordIdeal ℤ x ↔ aeval x F = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«mem_coordIdeal_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_mem_coordIdeal_iff_91c59b5516d7
