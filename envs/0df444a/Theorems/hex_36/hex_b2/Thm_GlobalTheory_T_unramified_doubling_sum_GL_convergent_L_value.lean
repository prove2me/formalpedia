-- Prove2me | Theorems.hex_36.hex_b2.Thm_GlobalTheory_T_unramified_doubling_sum_GL_convergent_L_value
-- name    : GlobalTheory.T.unramified_doubling_sum_GL_convergent_L_value
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:41:57.04805+00:00
-- url     : https://prove2.me/theorems/36b22190-dc28-56f4-8e36-22144a7f9887
-- title:
--   T: unramified doubling sum GL convergent L value
-- statement:
--   The T construction uses the unramified doubling sum GL convergent L value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedDoublingSumGLConvergentLValueStatement.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedDoublingSumGLConvergentLValueStatement.lean#L6-L18

import Mathlib
import Definitions.hex_c0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValue
import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_db.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedDoublingSumGLConvergentLValueStatement
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramified_doubling_sum_GL_convergent_L_value : GlobalTheory.Published.UnramifiedDoublingGL →
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k] (N : ℕ) [MeasurableSpace (GL (Fin N) k)] [BorelSpace (GL (Fin N) k)]
    (μK : Measure (GL (Fin N) k)) [μK.IsHaarMeasure], μK (KO k (Fin N)) = 1 →
  ∀ (ϖ : kˣ), valuation k (ϖ : k) = uniformizer k →
  ∀ (α : Fin N → ℂˣ) (ρ : ℝ), (∀ x, ‖(α x : ℂ)‖ ≤ (resCard k : ℝ) ^ ρ ∧ ‖(α x : ℂ)‖⁻¹ ≤ (resCard k : ℝ) ^ ρ) →
  ∀ ψ : GL (Fin N) k → ℂ, IsBorelSph k (borelParam (resCard k) α) ψ →
  ∀ s : ℂ, ρ - 1 / 2 < s.re →
    Summable (fun e : {e : Fin N → ℤ // Antitone e} => ‖(μK.real (cell k (Fin N) ϖ e) : ℂ) *
      ((resCard k : ℂ) ^ (-((N : ℂ) / 2 + s) * (sumAbs e.1 : ℂ)) * zonalInt μK ψ (torusElt k (Fin N) ϖ e))‖) ∧
    HasSum (fun e : {e : Fin N → ℤ // Antitone e} => (μK.real (cell k (Fin N) ϖ e) : ℂ) *
      ((resCard k : ℂ) ^ (-((N : ℂ) / 2 + s) * (sumAbs e.1 : ℂ)) * zonalInt μK ψ (torusElt k (Fin N) ϖ e)))
      (lFactor (resCard k) α (s + 1 / 2) * lFactor (resCard k) α⁻¹ (s + 1 / 2) * invNormFactor (resCard k) N s) := by sorry
