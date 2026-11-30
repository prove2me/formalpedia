-- Prove2me | Theorems.hex_10.hex_63.Thm_GlobalTheory_MomOne_lintegral_le_of_highest
-- name    : GlobalTheory.MomOne.lintegral_le_of_highest
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:01:02.896663+00:00
-- url     : https://prove2.me/theorems/1063c1c9-fbca-5c54-bd32-9acc3b80e5a9
-- title:
--   Mom One: lintegral le of highest
-- statement:
--   The Mom One construction uses the lintegral le of highest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L168-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L168-L252

import Mathlib
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeOfHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomOne
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.MomOne.lintegral_le_of_highest {X Ω : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [MeasurableSpace Ω]
    {m : Measure Ω} (hτ : IsURepOn (UJset ε) τ) (Λ : Fin n → ℝ) (D : Submodule ℂ H)
    (hD : ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → IsKStableOn ε τ S → S ≤ D) (T : H → Ω → X)
    (hadd : ∀ v ∈ D, ∀ w ∈ D, T (v + w) =ᵐ[m] T v + T w) (hsm : ∀ (a : ℂ), ∀ v ∈ D, T (a • v) =ᵐ[m] a • T v)
    (hme : ∀ v ∈ D, AEStronglyMeasurable (T v) m)
    (hinv : ∀ g ∈ Kset ε, ∀ v ∈ D, ∫⁻ x, ENNReal.ofReal (‖T (τ g v) x‖ ^ 2) ∂m =
      ∫⁻ x, ENNReal.ofReal (‖T v x‖ ^ 2) ∂m) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ S : Submodule ℂ H, FiniteDimensional ℂ S → IsKStableOn ε τ S →
      (∀ (μ : Fin n → ℝ) (v : H), v ∈ S → v ≠ 0 → IsWtOn (Kset ε) τ μ v → CDom ε μ Λ) →
      ∀ v ∈ S, ‖v‖ = 1 → IsWtOn (Kset ε) τ Λ v → ∫⁻ x, ENNReal.ofReal (‖T v x‖ ^ 2) ∂m ≤ ENNReal.ofReal C)
    (w : H) (hwL : w ∈ sSup {S | IsKTypeOf ε τ Λ S}) (hw1 : ‖w‖ = 1) :
    ∫⁻ x, ENNReal.ofReal (‖T w x‖ ^ 2) ∂m ≤ ENNReal.ofReal C := by sorry
