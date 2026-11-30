-- Prove2me | Theorems.hex_1f.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_coneMap_of_isMultiHomog_b086c80ed1c0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_coneMap_of_isMultiHomog_b086c80ed1c0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:32.469753+00:00
-- url     : https://prove2.me/theorems/1fb306c1-c5fc-5272-a29d-00f892a5ef96
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse cone Map of is Multi Homog b086c80ed1c0: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse cone Map of is Mu
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse cone Map of is Multi Homog b086c80ed1c0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Inverse cone Map of is Multi Homog b086c80ed1c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L192-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageInverse.lean#L192-L204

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_coneMap_of_isMultiHomog_b086c80ed1c0 {r : ℕ} (x : Ix (Fin r) → Ω) {F : MRing (GlobalTheory (Fin r))} {e : ℕ}
    (hF : IsMultiHomog (ι := GlobalTheory (Fin r)) F (fun _ => e)) :
    aeval (fun i => Polynomial.C (x i) * Polynomial.X) F = Polynomial.X ^ e * Polynomial.C (aeval x F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageInverse».«coneMap_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageInverse_coneMap_of_isMultiHomog_b086c80ed1c0
