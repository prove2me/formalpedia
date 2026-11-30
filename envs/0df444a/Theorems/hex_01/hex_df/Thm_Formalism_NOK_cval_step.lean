-- Prove2me | Theorems.hex_01.hex_df.Thm_Formalism_NOK_cval_step
-- name    : Formalism.NOK.cval_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:03:35.331705+00:00
-- url     : https://prove2.me/theorems/01df3afa-5dca-4dcc-897e-900fb2d7fa79
-- title:
--   NOK: cval step
-- statement:
--   The NOK construction uses the cval step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L45-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L45-L127

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.NOK.cval_step (hM : GaussMul) (hA : GaussAdd) (hC : GaussC) (hU : GaussUnit)
    (hE : GaussEis) {ϖ : O} (hϖ : Irreducible ϖ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (E : ℕ → Polynomial O) (u : ℕ → PowerSeries O)
    (hEis : ∀ s, (E s).IsEisensteinAt (Ideal.span {ϖ})) (hdeg : ∀ s, (E s).natDegree = ℓ ^ s)
    (hu : ∀ s, IsUnit (u s)) {ell g a b₀ b₁ s₀ s₁ k : ℕ} (hs : s₀ < s₁)
    (hmem : PowerSeries.C (ϖ ^ a) *
        (∏ s ∈ Finset.range ell, (u s * (E s : PowerSeries O)) ^ g) ^ 2 *
        (u s₀ * (E s₀ : PowerSeries O)) ^ b₀ ∈
      Ideal.span {PowerSeries.C (ϖ ^ k), (u s₁ * (E s₁ : PowerSeries O)) ^ b₁})
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hlt : (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ < b₁ * τ) :
    (k : ℝ) ≤ (a : ℝ) + 2 * g * ell + b₀ / ℓ * τ := by sorry
