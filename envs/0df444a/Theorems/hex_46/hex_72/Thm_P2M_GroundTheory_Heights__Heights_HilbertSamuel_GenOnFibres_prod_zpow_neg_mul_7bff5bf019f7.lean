-- Prove2me | Theorems.hex_46.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_zpow_neg_mul_7bff5bf019f7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_zpow_neg_mul_7bff5bf019f7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:28.296447+00:00
-- url     : https://prove2.me/theorems/46720c73-d626-5c09-aab1-158447c9026f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres prod zpow neg mul 7bff5bf019f7: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres prod zpow neg mul 7bff5bf019f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres prod zpow neg mul 7bff5bf019f7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres prod zpow neg mul 7bff5bf019f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L185-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L185-L188

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_zpow_neg_mul_7bff5bf019f7 (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (b : K → ℤ) :
    (∏ k, y ⟨k, c k⟩ ^ (-b k)) * ∏ k, y ⟨k, c k⟩ ^ (b k) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«prod_zpow_neg_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_prod_zpow_neg_mul_7bff5bf019f7
