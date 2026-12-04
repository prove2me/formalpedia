-- Prove2me | Theorems.hex_31.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_nelson_word_growth_estimate_5550a39dc0dd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_nelson_word_growth_estimate_5550a39dc0dd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:02:48.735718+00:00
-- url     : https://prove2.me/theorems/318dc745-4188-5a93-a8ce-ff8c54a260ad
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson nelson word growth estimate 5550a39dc0dd: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson nelson word growth estimate 5550a39dc0dd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson nelson word growth estimate 5550a39dc0dd construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson nelson word growth estimate 5550a39dc0dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L247-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L247-L278

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_nelson_word_growth_estimate_5550a39dc0dd (X : Fin d → Module.End ℂ M) (c : Fin d → Fin d → Fin d → ℂ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ l, c i j l • X l) (a : ℝ) (ha : 0 ≤ a)
    (hs : ∀ i u v, |(⟪X i u, v⟫_ℂ + ⟪u, X i v⟫_ℂ).re| ≤ a * ‖u‖ * ‖v‖)
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] (hV : ∀ u ∈ V, (∑ i, X i * X i) u ∈ V)
    (γ s : ℝ) (hs0 : 0 ≤ s) (hγ0 : 0 ≤ γ)
    (hγ : ∀ j, ∑ i, ∑ m, 2 * ‖c i j m‖ ≤ γ)
    (hΔ : ∀ u ∈ V, ‖(∑ i, X i * X i) u‖ ≤ s ^ 2 * ‖u‖) (k : ℕ) :
    ∀ l : List (Fin d), l.length = k → ∀ u ∈ V,
      ‖(l.map X).prod u‖ ≤ (s + γ + a * d + 1) ^ k * k.factorial * ‖u‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«nelson_word_growth_estimate» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_nelson_word_growth_estimate_5550a39dc0dd
