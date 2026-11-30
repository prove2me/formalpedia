-- Prove2me | solution 1 for WildeQIT.EntManip.lemma_19_4_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:06:13.715115+00:00
-- url     : https://prove2.me/submissions/9be40bb3-2262-4663-8997-caa857d7b773

import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_08.hex_45.Def_WildeQIT_EntManip_schmidtVec
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_7c.hex_ad.Def_WildeQIT_classicalTraceDist
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCT
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

theorem tr_cfc (A : Matrix n n ℂ) (hA : A.IsHermitian) (g : ℝ → ℝ) :
    (Matrix.trace (cfc g A)).re = ∑ i, g (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc]
  set U := hA.eigenvectorUnitary with hU
  set D : Matrix n n ℂ := diagonal (RCLike.ofReal ∘ g ∘ hA.eigenvalues) with hD
  have e : (Unitary.conjStarAlgAut ℂ _ U) D = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := rfl
  rw [e, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, hD, trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Function.comp, Complex.coe_algebraMap, Complex.ofReal_re]

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem tn_eq (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A = ∑ i, |hA.eigenvalues i| := by
  have sa : IsSelfAdjoint A := hA
  have h : CFC.sqrt (A.conjTranspose * A) = cfc (fun t : ℝ => ‖t‖) A := by
    rw [← Matrix.star_eq_conjTranspose]
    exact CFC.abs_eq_cfc_norm A sa
  unfold WildeQIT.traceNorm
  rw [h, tr_cfc A hA]
  exact Finset.sum_congr rfl (fun i _ => Real.norm_eq_abs _)

/-- The eigenvalue is the quadratic form at the eigenvector, which is a unit vector. -/
theorem eig_quad (A : Matrix n n ℂ) (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i = (star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis i))).re := by
  exact hA.eigenvalues_eq i

theorem trace_as_basis (A M : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∑ i, star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis i)) = M.trace := by
  set U : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hU
  have uu : U * star U = 1 := Unitary.coe_mul_star_self _
  have e : ∀ i, star ⇑(hA.eigenvectorBasis i) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis i)) = (star U * M * U) i i := by
    intro i
    have col : ∀ k, U k i = (hA.eigenvectorBasis i) k := fun k => hA.eigenvectorUnitary_apply k i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.star_apply, Matrix.mul_apply, Pi.star_apply, col]
    all_goals first | rfl | (congr 1) | skip
    all_goals exact Finset.sum_congr rfl (fun l _ => by rw [col])
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  show Matrix.trace (star U * M * U) = _
  rw [Matrix.trace_mul_cycle, uu, Matrix.one_mul]

end WCT
end

namespace WildeQIT.EntManip

/-- **Lemma 19.4.2** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8,
p. 547): "Let `p_X` and `q_X` be probability distributions such that `‖p_X − q_X‖₁ ≤ ε`. (19.92)
Then the quantum states `|ψ^p⟩_{AB} ≡ ∑_x √(p_X(x)) |x⟩_A|x⟩_B` and
`|ψ^q⟩_{AB} ≡ ∑_x √(q_X(x)) |x⟩_A|x⟩_B` are such that `‖ψ^p_{AB} − ψ^q_{AB}‖₁ ≤ 2√ε`." (19.93)

**Formalization Note** Distributions on a finite alphabet (published `WildeQIT.FinDist`);
`‖·‖₁` is the published `classicalTraceDist` for distributions and `traceNorm` for operators;
`ψ^p_{AB} = |ψ^p⟩⟨ψ^p|_{AB}` is the published `ObliviousRSP.pureState`. `ε ≥ 0` follows from (19.92). -/
theorem _root_.solution {X : Type} [Fintype X] [DecidableEq X] (p q : WildeQIT.FinDist X) (ε : ℝ)
    (h : WildeQIT.classicalTraceDist p.prob q.prob ≤ ε) :
    WildeQIT.traceNorm
        (ObliviousRSP.pureState (schmidtVec p.prob) - ObliviousRSP.pureState (schmidtVec q.prob))
      ≤ 2 * Real.sqrt ε  := by
  classical
  set ψ := WildeQIT.EntManip.schmidtVec p.prob with hψ
  set φ := WildeQIT.EntManip.schmidtVec q.prob with hφ
  set F : ℝ := ∑ x, Real.sqrt (p.prob x) * Real.sqrt (q.prob x) with hF
  have ip : ∀ (r s : X → ℝ), dotProduct (star (WildeQIT.EntManip.schmidtVec r)) (WildeQIT.EntManip.schmidtVec s)
      = ((∑ x, Real.sqrt (r x) * Real.sqrt (s x) : ℝ) : ℂ) := by
    intro r s
    unfold dotProduct WildeQIT.EntManip.schmidtVec
    rw [Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single x]
    · simp only [Pi.star_apply, if_true, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    · intro y _ hy
      simp only [Pi.star_apply, if_neg (Ne.symm hy), mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  have nrm : ∀ r : WildeQIT.FinDist X, ∑ x, Real.sqrt (r.prob x) * Real.sqrt (r.prob x) = 1 := by
    intro r
    rw [Finset.sum_congr rfl (fun x _ => Real.mul_self_sqrt (r.nonneg x))]
    exact r.sum_eq_one
  have pp : dotProduct (star ψ) ψ = 1 := by rw [hψ, ip, nrm, Complex.ofReal_one]
  have qq : dotProduct (star φ) φ = 1 := by rw [hφ, ip, nrm, Complex.ofReal_one]
  have pq : dotProduct (star ψ) φ = (F:ℂ) := by rw [hψ, hφ, ip]
  have qp : dotProduct (star φ) ψ = (F:ℂ) := by
    rw [hψ, hφ, ip, hF]; congr 1
    exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  set A := ObliviousRSP.pureState ψ with hA
  set B := ObliviousRSP.pureState φ with hB
  set D := A - B with hD
  have hAh : ∀ u : X × X → ℂ, (ObliviousRSP.pureState u).IsHermitian := by
    intro u
    show (Matrix.vecMulVec u (star u)).conjTranspose = _
    rw [Matrix.conjTranspose_vecMulVec, star_star]; rfl
  have herm : D.IsHermitian := (hAh ψ).sub (hAh φ)
  have mul : ∀ u v w z : X × X → ℂ, Matrix.trace (Matrix.vecMulVec u (star v) * Matrix.vecMulVec w (star z))
      = dotProduct (star v) w * dotProduct (star z) u := by
    intro u v w z
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u]
  have sq : (Matrix.trace (D * D)).re = 2 - 2 * F^2 := by
    have e : Matrix.trace (D * D) = 1 - (F:ℂ)*F - (F:ℂ)*F + 1 := by
      rw [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        hA, hB]
      unfold ObliviousRSP.pureState
      rw [mul, mul, mul, mul, pp, qq, pq, qp]; ring
    rw [e]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have sumsq : ∑ i, (herm.eigenvalues i)^2 = 2 - 2 * F^2 := by
    have h : cfc (fun t : ℝ => t^2) D = D * D := by
      have sa : IsSelfAdjoint D := herm
      rw [cfc_pow_id (R := ℝ) D 2 sa, pow_two]
    rw [← WCT.tr_cfc D herm (fun t => t^2), h, sq]
  have rank : (Finset.univ.filter (fun i => herm.eigenvalues i ≠ 0)).card ≤ 2 := by
    have r1 : D.rank ≤ 2 := by
      have e : D = (Matrix.of fun (x : X × X) (j : Fin 2) => ![ψ x, -(φ x)] j) * (Matrix.of fun (j : Fin 2) (y : X × X) => ![star (ψ y), star (φ y)] j) := by
        ext x y
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        show ψ x * star (ψ y) - φ x * star (φ y) = ψ x * star (ψ y) + -(φ x) * star (φ y)
        ring
      rw [e]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (le_of_eq (Fintype.card_fin 2)))
    rw [herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at r1
    exact r1
  rw [WCT.tn_eq D herm]
  have F1 : 1 - ε/2 ≤ F := by
    have d : ∑ x, (Real.sqrt (p.prob x) - Real.sqrt (q.prob x))^2 ≤ ∑ x, |p.prob x - q.prob x| := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      have a := Real.sqrt_nonneg (p.prob x)
      have b := Real.sqrt_nonneg (q.prob x)
      have e : p.prob x - q.prob x = (Real.sqrt (p.prob x) - Real.sqrt (q.prob x)) * (Real.sqrt (p.prob x) + Real.sqrt (q.prob x)) := by
        have := Real.sq_sqrt (p.nonneg x); have := Real.sq_sqrt (q.nonneg x); nlinarith
      rw [e, abs_mul, abs_of_nonneg (add_nonneg a b), pow_two]
      have : |Real.sqrt (p.prob x) - Real.sqrt (q.prob x)| ≤ Real.sqrt (p.prob x) + Real.sqrt (q.prob x) := by
        rw [abs_le]; constructor <;> linarith
      calc (Real.sqrt (p.prob x) - Real.sqrt (q.prob x)) * (Real.sqrt (p.prob x) - Real.sqrt (q.prob x))
          = |Real.sqrt (p.prob x) - Real.sqrt (q.prob x)| * |Real.sqrt (p.prob x) - Real.sqrt (q.prob x)| := (abs_mul_abs_self _).symm
        _ ≤ |Real.sqrt (p.prob x) - Real.sqrt (q.prob x)| * (Real.sqrt (p.prob x) + Real.sqrt (q.prob x)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have e : ∑ x, (Real.sqrt (p.prob x) - Real.sqrt (q.prob x))^2 = 2 - 2 * F := by
      have t : ∀ x, (Real.sqrt (p.prob x) - Real.sqrt (q.prob x))^2
          = Real.sqrt (p.prob x) * Real.sqrt (p.prob x) + Real.sqrt (q.prob x) * Real.sqrt (q.prob x) - 2 * (Real.sqrt (p.prob x) * Real.sqrt (q.prob x)) := fun x => by ring
      rw [Finset.sum_congr rfl (fun x _ => t x), Finset.sum_sub_distrib, Finset.sum_add_distrib, nrm, nrm, ← Finset.mul_sum, ← hF]
      ring
    have h' : ∑ x, |p.prob x - q.prob x| ≤ ε := h
    linarith
  have F0 : 0 ≤ F := Finset.sum_nonneg (fun x _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ε0 : 0 ≤ ε := le_trans (Finset.sum_nonneg (fun x _ => abs_nonneg _)) h
  have gap : 1 - F^2 ≤ ε := by
    rcases le_or_gt ε 1 with c | c
    · have : 0 ≤ 1 - ε/2 := by linarith
      have := mul_self_le_mul_self this F1
      nlinarith [sq_nonneg ε]
    · nlinarith [sq_nonneg F]
  set S := Finset.univ.filter (fun i => herm.eigenvalues i ≠ 0) with hS
  have restr : ∑ i, |herm.eigenvalues i| = ∑ i ∈ S, |herm.eigenvalues i| := by
    symm
    refine Finset.sum_filter_of_ne (fun i _ h0 e => h0 ?_)
    rw [e, abs_zero]
  have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => |herm.eigenvalues i|)
  have le2 : ∑ i ∈ S, |herm.eigenvalues i|^2 ≤ 2 - 2 * F^2 := by
    rw [← sumsq]
    simp only [sq_abs]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have fin : (∑ i, |herm.eigenvalues i|)^2 ≤ 4 * ε := by
    rw [restr]
    refine cs.trans ?_
    have c2 : (S.card : ℝ) ≤ 2 := by exact_mod_cast rank
    have := mul_le_mul c2 le2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)
    linarith
  have r : 2 * Real.sqrt ε = Real.sqrt (4 * ε) := by
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  rw [r]
  exact Real.le_sqrt_of_sq_le fin


end WildeQIT.EntManip

