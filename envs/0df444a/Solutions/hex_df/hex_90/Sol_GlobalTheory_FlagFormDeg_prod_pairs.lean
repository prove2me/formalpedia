-- Prove2me | solution 1 for GlobalTheory.FlagFormDeg.prod_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:48.954035+00:00
-- url     : https://prove2.me/submissions/9dbdf70a-000e-477c-bc5d-e60eb54344c5

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Theorems.hex_98.hex_8b.Thm_GlobalTheory_FlagFormDeg_vandermonde_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagFormDeg
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagFormDeg
theorem _root_.solution :
    (∏ e ∈ pairs ι N, ∑ x, C (inc e x) * X x : Pol ι N) =
      C ((-1) ^ dimFl ι N) * ∑ σ : ι → Equiv.Perm (Fin N),
        monomial (permExp σ) (∏ τ, ((Equiv.Perm.sign (σ τ) : ℤ) : ℝ)) := by
  have h1 : (∏ e ∈ pairs ι N, ∑ x, C (inc e x) * X x : Pol ι N) =
      ∏ τ : ι, ∏ a : Fin N, ∏ b ∈ Finset.Ioi a, (X (τ, b) - X (τ, a) : Pol ι N) := by
    rw [pairs, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr (by ext; simp) fun b hb => ?_
    rw [Finset.mem_Ioi] at hb
    simp [inc, hb, sub_mul, Finset.sum_sub_distrib, apply_ite (C : ℝ → Pol ι N), ite_mul]
  rw [h1]
  simp only [vandermonde_at]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, Finset.prod_univ_sum, Fintype.piFinset_univ]
  congr 1
  · rw [dimFl, mul_comm, Finset.card_univ]
    simp
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
    rfl
end GlobalTheory.FlagFormDeg
