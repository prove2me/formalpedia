-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.poly_s_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:57:06.699215+00:00
-- url     : https://prove2.me/submissions/8fde333e-42b9-4627-aa1f-6a1ebec16919

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Theorems.hex_d5.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_PB_killNone_formPoly
import Theorems.hex_91.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_PB_killNone_toWtS
import Theorems.hex_7d.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_PB_eval_toWt_gap
import Theorems.hex_e5.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_eval_toWtS_gapS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open MvPolynomial
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (N n : ℕ),
    (∀ (a : (Fin n → Option (Ψ × Fin N)) → ℝ),
      aeval (fun o : Option (Ψ × Fin N) => o.elim 0 X) (toWtS (formPoly n a))
        = toWt (formPoly n fun w => a fun j => some (w j))) ∧
    (∀ (Q : MvPolynomial (Ψ × Fin N) ℝ) (lam : Ψ × Fin N → ℝ), eval lam (toWt Q) = eval (gap lam) Q) ∧
    ∀ (Q : MvPolynomial (Option (Ψ × Fin N)) ℝ) (lam : Ψ × Fin N → ℝ) (s : ℝ),
      eval (fun o => o.elim s lam) (toWtS Q) = eval (gapS lam s) Q := by
  intro Ψ _ N n
  refine ⟨fun a => ?_, eval_toWt_gap, eval_toWtS_gapS⟩
  rw [killNone_toWtS, killNone_formPoly]
end GlobalTheory.CompanionTheory.Ar.PB
