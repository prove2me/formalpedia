-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.eval_lag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:13.010104+00:00
-- url     : https://prove2.me/submissions/acf92499-7cd8-494a-91fd-30bc76a1845a

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) (hx : ∀ ρ σ, ρ ≠ σ → x ρ ≠ x σ) (ρ σ : ι) :
    (lag x ρ).eval (x σ) = if σ = ρ then 1 else 0 := by
  simp only [lag, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X]
  split_ifs with h
  · subst h
    apply Finset.prod_eq_one
    intro τ hτ
    have hne : x σ - x τ ≠ 0 := sub_ne_zero.mpr (hx σ τ (Finset.ne_of_mem_erase hτ).symm)
    exact inv_mul_cancel₀ hne
  · apply Finset.prod_eq_zero (i := σ) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
    simp
end Formalism.FourierDecayAlt.P.NFx3
