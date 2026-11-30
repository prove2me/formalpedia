-- Prove2me | solution 1 for GlobalTheory.FlagDegSign.flagDeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:07:59.451541+00:00
-- url     : https://prove2.me/submissions/9b2044a8-e8e2-4d42-9d85-1ff6e7d8a20e

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
import Theorems.hex_ad.hex_79.Thm_GlobalTheory_FlagDegSign_sum_permExp
import Theorems.hex_bf.hex_42.Thm_GlobalTheory_FlagDegSign_multinomial_permExp
import Theorems.hex_64.hex_b3.Thm_GlobalTheory_FlagDegSign_signed_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagDegSign
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagDegSign
theorem _root_.solution (lam : ι → Fin N → ℝ) :
    flagDeg ι N lam = ((permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial : ℝ) *
      ∏ τ, ∏ i, ∏ j > i, (lam τ i - lam τ j) := by
  have hl : linRoot lam = ∑ x : ι × Fin N, (-lam x.1 x.2) • (X x : MvPolynomial (ι × Fin N) ℝ) := by
    simp [linRoot, smul_eq_C_mul]
  have hc : ∀ σ : ι → Equiv.Perm (Fin N), (linRoot lam ^ dimFl ι N).coeff (permExp σ) =
      ((permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial : ℝ) * ((-1) ^ dimFl ι N *
        ∏ τ, ∏ i, lam τ i ^ (N - 1 - ((σ τ i : Fin N) : ℕ))) := by
    intro σ
    rw [hl, coeff_linearCombination_X_pow_of_fintype, Finsupp.sum_fintype _ _ (fun _ => rfl),
      if_pos (sum_permExp σ), multinomial_permExp, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finset.prod_congr rfl (fun x _ => neg_pow (lam x.1 x.2) (permExp σ x)), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, sum_permExp, Fintype.prod_prod_type]
    simp [permExp]
  have hs : ((-1 : ℝ) ^ dimFl ι N) * (-1) ^ dimFl ι N = 1 := by
    rw [← mul_pow]; simp
  simp only [← signed_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, flagDeg, degFl, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hc, Finset.prod_mul_distrib]
  linear_combination (((permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial : ℝ) *
    (∏ τ, ((Equiv.Perm.sign (σ τ) : ℤ) : ℝ)) * ∏ τ, ∏ i, lam τ i ^ (N - 1 - ((σ τ i : Fin N) : ℕ))) * hs
end GlobalTheory.FlagDegSign
