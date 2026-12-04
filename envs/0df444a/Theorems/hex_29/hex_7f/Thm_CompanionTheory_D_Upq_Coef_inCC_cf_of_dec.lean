-- Prove2me | Theorems.hex_29.hex_7f.Thm_CompanionTheory_D_Upq_Coef_inCC_cf_of_dec
-- name    : CompanionTheory.D.Upq.Coef.inCC_cf_of_dec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:33:21.783029+00:00
-- url     : https://prove2.me/theorems/297f4278-adad-5dea-9a88-a0f40dd538d8
-- title:
--   Coef: in CC cf of dec
-- statement:
--   The Coef construction uses the in CC cf of dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/UniformCoefficientBounds/CoefGen.lean#L15-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/UniformCoefficientBounds/CoefGen.lean#L15-L69

import Mathlib
import Definitions.hex_69.hex_45.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefCC
import Definitions.hex_b1.hex_02.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefGen
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open CompanionTheory.D.Upq.Sm Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem CompanionTheory.D.Upq.Coef.inCC_cf_of_dec (hK : PI.KFinSmooth) {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
    {lam : Fin (2 * r + k + 1) → ℝ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {σ : Mx k r → (H →L[ℂ] H)}
    (hlam : Formalism.QuantumDeterminants.IsHCParam lam) (hσ : PI.UpqRep.IsDSHpk k r ε lam σ)
    {w : H}
    (hw : PI.UpqRep.IsKFinHpk (k := k) (r := r) σ w) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (x₀ : E) {A : ℝ}
    (hdec : ∀ a ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ,
      ∀ b ∈ PI.UpqRep.smoothVecs (k := k) (r := r) σ,
      ∃ C : ℝ, ∀ g ∈ B.GV k r, B.gN g ^ A * ‖⟪a, σ g b⟫_ℂ‖ ≤ C) (m : ℕ) :
    B.InCC A m (cf σ x₀ w w) := by sorry
