-- Prove2me | solution 1 for GlobalTheory.Harm.rowDegree_le_of_rowAdd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:43:18.515294+00:00
-- url     : https://prove2.me/submissions/120f41c3-9816-481a-a47b-c9d4203e61c5

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjEmbRt
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate
import Theorems.hex_a8.hex_f4.Thm_GlobalTheory_Harm_eval_rowAdd
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_Harm_map_rowAdd
import Theorems.hex_d3.hex_b7.Thm_GlobalTheory_Harm_rowAdd_eq_self_of_forall_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.Harm
variable {T κ : Type*} [Fintype κ] {p q : ℕ}
namespace GlobalTheory.Harm
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {t : T}
    {r r' : Fin p ⊕ Fin q} (hr : r ≠ r') {P : Poly R T p q κ} (hP : P ≠ 0) {d d' : ℕ}
    (hd : IsWeightedHomogeneous (rowInd t r) P d) (hd' : IsWeightedHomogeneous (rowInd t r') P d')
    (h : ∀ s : ℤ, rowAdd t r r' (s : R) P = P) : d' ≤ d := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  haveI : CharZero K := charZero_of_injective_algebraMap hinj
  have hinv (s : K) : rowAdd t r r' s (map (algebraMap R K) P) = map (algebraMap R K) P :=
    rowAdd_eq_self_of_forall_int (fun s => by
      rw [← map_intCast (algebraMap R K), ← map_rowAdd, h]) s
  have hmap {w : Var T p q κ → ℕ} {e : ℕ} (he : IsWeightedHomogeneous w P e) :
      IsWeightedHomogeneous w (map (algebraMap R K) P) e := fun m hm =>
    he fun e => hm (by rw [coeff_map, e, map_zero])
  have hQ : map (algebraMap R K) P ≠ 0 := fun e => hP (map_injective _ hinj (by rw [e, map_zero]))
  replace hd := hmap hd
  replace hd' := hmap hd'
  generalize map (algebraMap R K) P = Q at hinv hQ hd hd'
  refine hQ (MvPolynomial.funext fun z => ?_)
  let f : Var T p q κ → Polynomial K := fun v => Polynomial.C (z v) +
    if v.1 = t ∧ v.2.1 = r then Polynomial.C (z (t, r', v.2.2)) * Polynomial.X else 0
  let g : Var T p q κ → Polynomial K := fun v =>
    if v.1 = t ∧ v.2.1 = r' then Polynomial.C (z (t, r, v.2.2)) else f v
  have hev (u : Var T p q κ → Polynomial K) (s : K) :
      (aeval u Q).eval s = eval (fun v => (u v).eval s) Q := by
    rw [← Polynomial.coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    change Polynomial.aeval s (aeval u Q) = aeval _ Q
    rw [comp_aeval_apply]
  have hscale (c : K) (x : Var T p q κ → K) :
      eval (fun v => c ^ rowInd t r' v * x v) Q = c ^ d' * eval x Q := by
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← hd' (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
      smul_eq_mul, mul_comm (m _)]
    ring
  have hid : Polynomial.X ^ d' * aeval f Q = Polynomial.C ((-1) ^ d') * aeval g Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      (((Set.finite_singleton (0 : K)).infinite_compl).mono fun s hs => ?_)
    have hs : s ≠ 0 := hs
    have h1 : eval (fun v => (f v).eval s) Q = (-s⁻¹) ^ d' * eval (fun v => (g v).eval s) Q := by
      rw [← hscale]
      conv_lhs => rw [← hinv (-s⁻¹), eval_rowAdd]
      congr 2
      funext ⟨t', r'', k⟩
      rw [rowInd_apply]
      by_cases e : t' = t ∧ r'' = r'
      · obtain ⟨rfl, rfl⟩ := e
        simp only [f, g, hr.symm, and_self, and_false, if_true, if_false, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, add_zero, pow_one]
        linear_combination (-z (t', r'', k)) * mul_inv_cancel₀ hs
      · simp [g, e]
    rw [Set.mem_setOf_eq, Polynomial.eval_mul, Polynomial.eval_mul, hev, hev, h1,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← mul_assoc, ← mul_pow,
      mul_neg, mul_inv_cancel₀ hs]
  have hg (v : Var T p q κ) : (g v).natDegree ≤ rowInd t r v := by
    rw [rowInd_apply]
    simp only [g, f]
    split_ifs
    · simp
    · simp
    · compute_degree
    · simp
  have hdeg : (aeval g Q).natDegree ≤ d := by
    rw [aeval_def, eval₂_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [← hd (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun v _ => Polynomial.natDegree_pow_le.trans ?_))
    exact Nat.mul_le_mul_left _ (hg v)
  have := congrArg (fun F : Polynomial K => F.coeff d') hid
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt),
    mul_zero] at this
  rw [Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero, hev] at this
  rw [map_zero, ← this]
  congr 2
  funext v
  simp only [f]
  split_ifs <;> simp
end GlobalTheory.Harm
