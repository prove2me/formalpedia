-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.alt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:37.682334+00:00
-- url     : https://prove2.me/submissions/108ae5da-6c4d-4918-8699-aa49796d0bbe

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_4d.hex_2e.Thm_Formalism_DegreeFormula_PPowSum_permExp_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution :
    (∑ σ : ι → Equiv.Perm (Fin N), monomial (permExp σ) (∏ τ, ((Equiv.Perm.sign (σ τ) : ℤ) : ℝ)) : Pol ι N) =
      ∏ p ∈ Finset.univ.filter (fun p : ι × Fin N × Fin N => p.2.1 < p.2.2), rootP p := by
  have h1 : ∀ τ : ι, (∏ a : Fin N, ∏ b : Fin N, if a < b then rootP (τ, a, b) else 1) =
      ∑ s : Equiv.Perm (Fin N), C ((Equiv.Perm.sign s : ℤ) : ℝ) *
        ∏ i : Fin N, (X (τ, i) : Pol ι N) ^ (N - 1 - (s i : ℕ)) := by
    intro τ
    have h := Matrix.det_projVandermonde (fun _ : Fin N => (1 : Pol ι N)) (fun i => X (τ, i))
    rw [← Matrix.det_transpose, Matrix.det_apply'] at h
    simp only [Matrix.transpose_apply, Matrix.projVandermonde_apply, one_pow, one_mul, Fin.val_rev] at h
    calc _ = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((X (τ, i) : Pol ι N) - X (τ, j)) := by
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr (by ext; simp) fun b _ => rfl
      _ = _ := by
          rw [← h]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_intCast]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          omega
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  simp only [Fintype.prod_prod_type, h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, map_prod]
  simp only [PPowSum.permExp_apply]
end GlobalTheory.HodgeDegPos
