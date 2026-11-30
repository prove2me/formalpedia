-- Prove2me | Theorems.hex_42.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedAt_of_isBoundedH_63911860fb1e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedAt_of_isBoundedH_63911860fb1e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:55.3455+00:00
-- url     : https://prove2.me/theorems/42dda23f-f149-579c-8ddd-2c1c3077dbc4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded At of is Bounded H 63911860fb1e: P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded At of is Bounded H 63911860fb1e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded At of is Bounded H 63911860fb1e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Bounded At of is Bounded H 63911860fb1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsBoundedAtOfIsBoundedH.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsBoundedAtOfIsBoundedH.lean#L31-L33

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_27.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsBoundedAtOfIsBoundedH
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedAt_of_isBoundedH_63911860fb1e {P : Ideal (MRing ι)} {y : (Σ k, ι k) → Ω} {A : HermLine ι} {τ : ℕ} {c : ℝ}
    {s : Ω} (hs : IsBoundedH P y A τ c s) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts P) : IsBoundedAt y A τ c s z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isBoundedAt_of_isBoundedH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedAt_of_isBoundedH_63911860fb1e
