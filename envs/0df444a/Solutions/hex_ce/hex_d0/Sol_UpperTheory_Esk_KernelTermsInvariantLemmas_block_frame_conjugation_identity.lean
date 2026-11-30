-- Prove2me | solution 1 for UpperTheory.Esk.KernelTermsInvariantLemmas.block_frame_conjugation_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:23:55.18982+00:00
-- url     : https://prove2.me/submissions/3915fe0b-b609-4590-b440-b62c6fa6e4b8

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
namespace UpperTheory.Esk.KernelTermsInvariantLemmas
theorem _root_.solution (hco : ∀ (k : ℕ) (g h : GL (Fin 2) ℝ) (z : P), j1 k (g * h) z = j1 k g (h • z) * j1 k h z)
    (hn : ∀ (k : ℕ) (g : GL (Fin 2) ℝ) (z : P), j1 k g z ≠ 0)
    (hq : ∀ (k : ℕ) (g : GL (Fin 2) ℝ) (z w : P), q1 k (g • z) (g • w) * j1 k g w = j1 k g z * q1 k z w)
    (k : ℕ) (G g : GL (Fin 2) ℝ) (w : P) :
    q1 k (G • w) (G • g • w) * j1 k (G * g * G⁻¹) (G • w) = q1 k w (g • w) * j1 k g w := by
  have h1 : j1 k 1 w = 1 := by
    have e := hco k 1 1 w
    rw [one_mul, one_smul] at e
    have hne := hn k 1 w
    have h0 : j1 k 1 w * (j1 k 1 w - 1) = 0 := by rw [mul_sub, mul_one, ← e, sub_self]
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 hne
    · exact sub_eq_zero.1 h0
  have hAB : j1 k G⁻¹ (G • w) * j1 k G w = 1 := by
    rw [← hco, inv_mul_cancel, h1]
  have e1 : j1 k (G * g * G⁻¹) (G • w) = j1 k G (g • w) * j1 k g w * j1 k G⁻¹ (G • w) := by
    rw [hco, inv_smul_smul, hco]
  have e2 := hq k G w (g • w)
  rw [e1]
  linear_combination (j1 k g w * j1 k G⁻¹ (G • w)) * e2 + (q1 k w (g • w) * j1 k g w) * hAB
end UpperTheory.Esk.KernelTermsInvariantLemmas
