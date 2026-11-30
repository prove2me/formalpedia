-- Prove2me | Theorems.hex_1b.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_common_denom_4d4d82640fa6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_common_denom_4d4d82640fa6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:01:08.17045+00:00
-- url     : https://prove2.me/theorems/1ba469c4-bed3-5aaa-90cf-0b1a6e8722a9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value common denom 4d4d82640fa6: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value common denom 4d4d82640fa6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value common denom 4d4d82640fa6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Point Value common denom 4d4d82640fa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L194-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionPointValue.lean#L194-L226

import Mathlib
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_common_denom_4d4d82640fa6 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n r : ℕ} (hrel : IsRelevant (mCoordIdeal y))
    (s : Fin r → Ω) (hs : ∀ i, s i ∈ chartLat y a n) :
    ∃ (e e' : K → ℕ) (h : MRing ι) (g : Fin r → MRing ι),
      IsMultiHomog h e' ∧ (∀ i, IsMultiHomog (g i) e) ∧ (∀ k, (e k : ℤ) = e' k + n * a k) ∧
      aeval y h ≠ 0 ∧ ∀ i, aeval y (g i) = s i * aeval y h := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionPointValue».«common_denom» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_common_denom_4d4d82640fa6
