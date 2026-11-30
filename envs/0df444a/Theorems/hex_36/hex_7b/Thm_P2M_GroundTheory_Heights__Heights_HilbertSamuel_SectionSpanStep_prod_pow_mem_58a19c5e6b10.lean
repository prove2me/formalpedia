-- Prove2me | Theorems.hex_36.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_prod_pow_mem_58a19c5e6b10
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_prod_pow_mem_58a19c5e6b10
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:27:35.743863+00:00
-- url     : https://prove2.me/theorems/367b714d-61c6-4112-87e4-9053b5f16b27
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step prod pow mem 58a19c5e6b10: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step prod pow mem 58a19c5e6b10
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step prod pow mem 58a19c5e6b10 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step prod pow mem 58a19c5e6b10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSpanStep.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSpanStep.lean#L32-L45

import Mathlib
import Definitions.hex_01.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSpanStep
import Definitions.hex_e9.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepHomog
import Definitions.hex_1e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSerreGraded
import Definitions.hex_43.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionSpanStep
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionSpanStep
variable {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_prod_pow_mem_58a19c5e6b10 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {q : ℕ} {w : Fin q → Ω}
    (hw : ∀ j, w j ∈ chartLat y a 1) (ν : Fin q → ℕ) (S : Finset (Fin q)) :
    ∏ j ∈ S, w j ^ ν j ∈ chartLat y a (∑ j ∈ S, ν j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionSpanStep».«prod_pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_prod_pow_mem_58a19c5e6b10
