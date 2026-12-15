-- Prove2me | solution 1 for SpecBeyondKW.proposition_6_2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T20:41:56.003668+00:00
-- url     : https://prove2.me/submissions/870acc3d-3af6-4dd3-bbcf-e9fd9f0ab17b

import Mathlib
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

open SpecBeyondKW MixedCloning.Optimal

/- Trace-distance PCA. Proposition 6.2, Pelecanos, Spilecki, Tang and Wright,
   arXiv:2607.27117v1, pp. 46–48. Statement by Iris Ye. Proof for Alexander
   Richard Towell by Shannon (OpenAI Codex, GPT-6) and Codex subagents.
   We compress a single sign observable to bound the residual.
   Imports Theorem 4.8 by bhiaibogf 1185d498-9389-45fc-9a14-33841afa12c0.
   Reuses our Corollary 4.13 (9b52776a-e1c7-47ff-a5b2-c7f72c5bb109),
   Lemma 5.4 (9dfac720-ff76-4ee8-a0da-27925849a8a1) and projection and
   sample estimates from Proposition 6.5 (0fe76679-504c-4663-a9cb-4f67eb2dfa98). -/


namespace KWMeet

/-- Match the sorted Fin indexing of spec with Mathlib's eigenvector indices. -/
private noncomputable def orderIndex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem ordered {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (i : Fin d) :
    spec A i = h.eigenvalues (orderIndex d i) := by
  rw [spec, dif_pos h]
  simp [Matrix.IsHermitian.eigenvalues, orderIndex]

theorem basis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    ∃ u : Fin d → Fin d → ℂ, IsOrderedEigenbasis A u := by
  let e := orderIndex d
  refine ⟨fun i => h.eigenvectorBasis (e i), ?_, ?_⟩
  · intro i j
    have hu := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e i) (e j))
      h.eigenvectorUnitary.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      h.eigenvectorUnitary_apply, dotProduct] using hu
  · intro i
    rw [ordered h]
    exact h.mulVec_eigenvectorBasis (e i)

theorem antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    Antitone (spec A) := by
  rw [spec, dif_pos h]
  exact fun _ _ hij => h.eigenvalues₀_antitone hij

theorem nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.PosSemidef)
    (i : Fin d) : 0 ≤ spec A i := by
  rw [ordered h.isHermitian]
  exact h.eigenvalues_nonneg _

theorem trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    (∑ i, spec A i) = A.trace.re := by
  calc
    _ = ∑ i, h.eigenvalues (orderIndex d i) :=
      Finset.sum_congr rfl fun i _ => ordered h i
    _ = ∑ i, h.eigenvalues i := Equiv.sum_comp (orderIndex d) h.eigenvalues
    _ = A.trace.re := by
      have ht := h.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum] using (congrArg Complex.re ht).symm

end KWMeet
namespace KWFan

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

private lemma conj_pair {d : ℕ} (v w : Fin d → ℂ) :
    star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
  simp [dotProduct, star_sum, star_mul]

private lemma conj_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem self_re {d : ℕ} (w : Fin d → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, conj_sq, Complex.ofReal_re]

theorem reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) (i : Fin d) :
    w i = ∑ j, u j i * (star (u j) ⬝ᵥ w) := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u j i
  have hU : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu a b
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hw : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  exact congrFun hw.symm i

private lemma vec_reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) (i : Fin d) :
    (A *ᵥ w) i = ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) := by
  calc
    _ = ∑ t, A i t * ∑ j, u j t * (star (u j) ⬝ᵥ w) :=
      Finset.sum_congr rfl fun t _ => congrArg (A i t * ·) (reconstruct hu w t)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma diagonal_form {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℝ)
    (ha : ∀ j, A *ᵥ u j = (a j : ℂ) • u j) (w : Fin d → ℂ) :
    expect A w = ∑ j, a j * ‖star (u j) ⬝ᵥ w‖ ^ 2 := by
  have h : star w ⬝ᵥ (A *ᵥ w) =
      ∑ j, (a j : ℂ) * (star w ⬝ᵥ u j) * (star (u j) ⬝ᵥ w) := by
    calc
      _ = ∑ i, star (w i) * ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (star (w i) * ·) (vec_reconstruct hu A w i)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha]
        generalize (star (u j) ⬝ᵥ w) = c
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [expect, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_pair, mul_assoc, conj_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis A u) (w : Fin d → ℂ) :
    expect A w = ∑ j, spec A j * ‖star (u j) ⬝ᵥ w‖ ^ 2 :=
  diagonal_form hu.1 A (spec A) hu.2 w

theorem parseval {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) :
    (∑ j, ‖star (u j) ⬝ᵥ w‖ ^ 2) = ∑ j, ‖w j‖ ^ 2 := by
  have h := diagonal_form hu 1 (fun _ => 1) (by intro j; simp) w
  simpa only [expect, Matrix.one_mulVec, self_re, one_mul] using h.symm

end KWFan

namespace KWCompress

variable {d : ℕ} {v : Fin d → Fin d → ℂ} {k : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}

lemma projHerm (v : Fin d → Fin d → ℂ) (k : ℕ) : (topProj v k)ᴴ = topProj v k := by
  rw [topProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [Matrix.conjTranspose_apply, MixedCloning.Optimal.pure, mul_comm]

lemma projApply (v : Fin d → Fin d → ℂ) (k : ℕ) (x : Fin d → ℂ) :
    topProj v k *ᵥ x = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k),
      (star (v j) ⬝ᵥ x) • v j := by
  rw [topProj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  simp only [MixedCloning.Optimal.pure, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma on_basis (hv : IsOrderedEigenbasis B v) (j : Fin d) (hj : j.val < k) :
    topProj v k *ᵥ v j = v j := by
  rw [projApply, Finset.sum_eq_single_of_mem j (by simp [hj]), hv.1, if_pos rfl, one_smul]
  intro a _ ha
  rw [hv.1, if_neg ha, zero_smul]

lemma twice (hv : IsOrderedEigenbasis B v) (x : Fin d → ℂ) :
    topProj v k *ᵥ (topProj v k *ᵥ x) = topProj v k *ᵥ x := by
  rw [projApply v k x, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Matrix.mulVec_smul, on_basis hv _ (Finset.mem_filter.mp hj).2]

end KWCompress

namespace KWCompress

variable {d n : ℕ} {k : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}


lemma subtract (A B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    expect (B - A) x = expect B x - expect A x := by
  rw [expect, expect, expect, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]


lemma unit (hu : IsOrderedEigenbasis A u) (i : Fin d) : IsUnitVec (u i) := by
  rw [IsUnitVec, ← KWFan.self_re, hu.1, if_pos rfl, Complex.one_re]

lemma eigen_expect (hu : IsOrderedEigenbasis A u) (i : Fin d) :
    expect A (u i) = spec A i := by
  simp only [expect, hu.2, dotProduct_smul, hu.1, if_true, smul_eq_mul, mul_one, Complex.ofReal_re]


end KWCompress


namespace SpecBeyondKW
open MixedCloning.Optimal

/- Compare bhiaibogf's private mixEst_isHermitian in the accepted proof
of Theorem 4.8. Here we compute each partial-trace entry directly. -/
lemma kw_estimator_selfadjoint {d r : ℕ} (n : ℕ) (v : Fin d × Fin r → ℂ) :
    (mixEst n v).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp only [mixEst, ptrace2, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hij : i = j <;> simp [gpsEst, MixedCloning.Optimal.pure,
    hij, eq_comm, mul_comm]

end SpecBeyondKW


namespace PCA
theorem sample {K ε : ℝ} {k d n : ℕ} (hK : 0 < K)
    (hk : 1 ≤ k) (hd : k ≤ d) (he : 0 < ε)
    (hb : K ^ 2 * k * d / ε ^ 2 ≤ n) :
    0 < n ∧ K * Real.sqrt (k * d / n) ≤ ε := by
  have hk' : 0 < k := hk
  have hd' : 0 < d := hk'.trans_le hd
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hb
  refine ⟨by exact_mod_cast hn, ?_⟩
  apply le_of_sq_le_sq _ he.le
  rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ k * d / n), ← mul_div_assoc]
  apply (div_le_iff₀ hn).mpr
  rw [← mul_assoc, mul_comm (ε^2)]
  exact (div_le_iff₀ (sq_pos_of_pos he)).mp hb
end PCA


namespace ProjectorWitness

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d : ℕ}

def diagOp (U : unitary (Mat d)) (x : Fin d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (x i : ℂ)))

lemma spectral {A : Mat d} (h : A.IsHermitian) :
    A = diagOp h.eigenvectorUnitary h.eigenvalues := h.spectral_theorem

lemma diag_mul (U : unitary (Mat d)) (x y : Fin d → ℝ) :
    diagOp U x * diagOp U y = diagOp U (fun i => x i * y i) := by
  unfold diagOp
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

lemma diag_one (U : unitary (Mat d)) : diagOp U (fun _ => 1) = 1 := by
  simp [diagOp]

lemma diag_sub (U : unitary (Mat d)) (x y : Fin d → ℝ) :
    diagOp U x - diagOp U y = diagOp U (fun i => x i - y i) := by
  unfold diagOp
  rw [← map_sub]
  simp [Matrix.diagonal_sub]

lemma diag_herm (U : unitary (Mat d)) (x : Fin d → ℝ) :
    (diagOp U x).IsHermitian := by
  change star (diagOp U x) = diagOp U x
  simp only [diagOp, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_def, Complex.star_def, Complex.conj_ofReal]

lemma diag_nonneg (U : unitary (Mat d)) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ diagOp U x := by
  have hd : (diagonal (fun i => (x i : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hx i
  rw [diagOp, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (hd.mul_mul_conjTranspose_same _).nonneg

lemma diag_trace (U : unitary (Mat d)) (x : Fin d → ℝ) :
    (diagOp U x).trace.re = ∑ i, x i := by
  rw [diagOp, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    show star (U : Mat d) * U = 1 from U.property.1, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma diag_inj (U : unitary (Mat d)) :
    Function.Injective (diagOp U) := by
  intro x y h
  have e := (Unitary.conjStarAlgAut ℂ _ U).injective h
  funext i
  exact Complex.ofReal_injective ((Matrix.diagonal_eq_diagonal_iff.mp e) i)

lemma trace_projector {P : Mat d} (hP : P.IsHermitian) (hid : P * P = P) :
    P.trace.re = (P.rank : ℝ) := by
  have h := hid
  rw [spectral hP,diag_mul] at h
  have e := diag_inj _ h
  have hval (i : Fin d) : hP.eigenvalues i = if hP.eigenvalues i ≠ 0 then 1 else 0 := by
    have hi : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := congrFun e i
    by_cases hx : hP.eigenvalues i = 0
    · simp [hx]
    · rw [if_pos hx]
      exact mul_left_cancel₀ hx (hi.trans (mul_one _).symm)
  have ht : P.trace.re = ∑ i, hP.eigenvalues i :=
    (congrArg (fun Y : Mat d => Y.trace.re) (spectral hP)).trans (diag_trace _ _)
  rw [ht, hP.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc
    _ = ∑ i, if hP.eigenvalues i ≠ 0 then (1:ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ => hval i
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- The sum of singular values equals the trace of the positive square root.
No eigenvalue ordering is required. -/
lemma singular_sum (A : Mat d) :
    (∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)) =
      (CFC.sqrt (Aᴴ * A)).trace.re := by
  let h := Matrix.isHermitian_conjTranspose_mul_self A
  let f := fun i => Real.sqrt (h.eigenvalues i)
  let U := h.eigenvectorUnitary
  have hsq : diagOp U f * diagOp U f = Aᴴ * A := by
    rw [diag_mul]
    refine Eq.trans ?_ (spectral h).symm
    apply congrArg (diagOp U)
    funext i
    exact Real.mul_self_sqrt ((Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i)
  rw [CFC.sqrt_unique hsq (diag_nonneg _ _ fun _ => Real.sqrt_nonneg _), diag_trace]

end
end ProjectorWitness

namespace ProjectorWitness

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

variable {d : ℕ} {P A E : Mat d}

/-- Extend the sign of a Hermitian matrix by +1 on its kernel.
The difference from the identity factors through A, so the sign
commutes with every orthogonal projection acting as identity on A. -/
theorem sign_matrix (hA : A.IsHermitian) (hP : P.IsHermitian) (hPA : P * A = A) :
    ∃ S : Mat d, S.IsHermitian ∧ S * S = 1 ∧ P * S = S * P ∧
      S * A = CFC.sqrt (Aᴴ * A) := by
  let U := hA.eigenvectorUnitary
  let x := hA.eigenvalues
  let s := fun i => if x i < 0 then (-1:ℝ) else 1
  let S := diagOp U s
  have hS : S.IsHermitian := diag_herm _ _
  have ha : A = diagOp U x := spectral hA
  have hsq : S * S = 1 := by
    rw [show S = diagOp U s from rfl, diag_mul, ← diag_one U]
    apply congrArg (diagOp U)
    funext i
    simp only [s]
    split <;> norm_num
  have hcom : P * S = S * P := by
    let y := fun i => (s i - 1) / x i
    have hfactor : S - 1 = A * diagOp U y := by
      rw [show S = diagOp U s from rfl, ← diag_one U, diag_sub, ha, diag_mul]
      apply congrArg (diagOp U)
      funext i
      by_cases hz : x i = 0
      · simp [s,hz]
      · exact (mul_div_cancel₀ _ hz).symm
    have hl : P * (S - 1) = S - 1 := by
      rw [hfactor, ← Matrix.mul_assoc, hPA]
    have hr := congrArg Matrix.conjTranspose hl
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      hS.eq,hP.eq] at hr
    rw [Matrix.mul_sub, Matrix.mul_one] at hl
    rw [Matrix.sub_mul, Matrix.one_mul] at hr
    calc
      _ = (P * S - P) + P := (sub_add_cancel _ _).symm
      _ = S * P := by rw [hl,← hr,sub_add_cancel]
  refine ⟨S,hS,hsq,hcom,?_⟩
  have habs : S * A = diagOp U (fun i => |x i|) := by
    rw [show S = diagOp U s from rfl, ha, diag_mul]
    apply congrArg (diagOp U)
    funext i
    by_cases hn : x i < 0
    · simp [s, hn, abs_of_neg hn]
    · simp [s, hn, abs_of_nonneg (le_of_not_gt hn)]
  symm
  apply CFC.sqrt_unique
  · rw [habs, diag_mul, hA.eq, ha, diag_mul]
    apply congrArg (diagOp U)
    funext i
    simpa only [pow_two] using sq_abs (x i)
  · rw [habs]
    exact diag_nonneg _ _ fun i => abs_nonneg _


end
end ProjectorWitness


namespace PCA
open Matrix
open scoped ComplexConjugate

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}

theorem proj_sq (hv : IsOrderedEigenbasis B v) (k : ℕ) :
    topProj v k * topProj v k = topProj v k := by
  ext i j
  have h := KWCompress.twice (k:=k) hv (Pi.single j 1)
  rw [Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h i

theorem proj_tr (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) (k : ℕ) :
    rtr (topProj v k * A) = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k),
      expect A (v i) := by
  rw [rtr, topProj, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm, expect]
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    MixedCloning.Optimal.pure, Pi.star_apply, Complex.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem proj_rank (hv : IsOrderedEigenbasis B v) {k : ℕ} (hk : k ≤ d) :
    (topProj v k).rank = k := by
  have hr := ProjectorWitness.trace_projector
    (P := topProj v k) (KWCompress.projHerm v k) (proj_sq hv k)
  have ht := proj_tr 1 v k
  rw [Matrix.mul_one, rtr, hr] at ht
  have he (i : Fin d) : expect 1 (v i) = 1 := by
    rw [expect, Matrix.one_mulVec, hv.1, if_pos rfl, Complex.one_re]
  have e : (Finset.univ.filter fun i : Fin d => i.val < k) =
      Finset.univ.image (fun j : Fin k => Fin.castLE hk j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨i.val,h⟩, rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  simp only [he, Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  rw [e, Finset.card_image_of_injective _ (by
    intro i j hij
    exact Fin.ext (congrArg (fun a : Fin d => a.val) hij)),
    Finset.card_univ, Fintype.card_fin] at ht
  exact_mod_cast ht

end PCA


namespace PCA
open Matrix
open scoped MatrixOrder

variable {d : ℕ} {A P Q : Matrix (Fin d) (Fin d) ℂ}

lemma square_pos (ha : A.PosSemidef) (hp : P.IsHermitian) :
    0 ≤ rtr (P * P * A) := by
  have hn := (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same P).trace_nonneg).1
  rw [hp.eq, Matrix.trace_mul_cycle] at hn
  exact hn

lemma rank_bound (P Q : Matrix (Fin d) (Fin d) ℂ) :
    (P-Q).rank ≤ P.rank + Q.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (P-Q).mulVecLin ≤
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
    rintro y ⟨x,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show P *ᵥ x ∈ LinearMap.range P.mulVecLin from ⟨x,rfl⟩))
      (Submodule.mem_sup_right (show Q *ᵥ x ∈ LinearMap.range Q.mulVecLin from ⟨x,rfl⟩))
  apply le_trans (Submodule.finrank_mono h)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P.mulVecLin)
    (LinearMap.range Q.mulVecLin)
  omega

lemma proj_error (ha : A.PosSemidef) (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (pi : P*P = P) (qi : Q*Q = Q) :
    rtr ((P-Q)*(P-Q)*A) ≤ 2 * (rtr (P*A) + rtr (Q*A)) := by
  have h := square_pos ha (hp.add hq)
  have hid : (P+Q)*(P+Q) = (P+Q)+(P+Q) - (P-Q)*(P-Q) := by
    simp only [add_mul,mul_add,sub_mul,mul_sub,pi,qi]
    abel
  rw [hid,sub_mul,add_mul,add_mul] at h
  simp only [rtr,Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re] at h ⊢
  linarith only [h]

lemma comp_error (ha : A.PosSemidef) (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (pi : P*P = P) (qi : Q*Q = Q) :
    rtr ((P-Q)*(P-Q)*A) ≤ 2 * (rtr A - rtr (P*A) + (rtr A - rtr (Q*A))) := by
  have h := proj_error ha (isHermitian_one.sub hq) (isHermitian_one.sub hp)
    (by simp [sub_mul,mul_sub,qi]) (by simp [sub_mul,mul_sub,pi])
  rw [show (1-Q)-(1-P) = P-Q by abel, sub_mul 1, sub_mul 1, one_mul] at h
  simp only [rtr,Matrix.trace_sub,Complex.sub_re] at h ⊢
  linarith only [h]
end PCA


namespace KWFan

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

/-- Subtract the eigenvalue in the last retained position. Positive
    differences are capped using the column bound, negative ones by zero. -/
private lemma prefix_cap {d : ℕ} (z p : Fin d → ℝ) (hz : Antitone z)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (k : ℕ) (hk : k ≤ d) (hk0 : k ≠ 0)
    (ht : (∑ i, p i) = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (1:ℝ)) :
    (∑ i, z i * p i) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), z i := by
  let c := z ⟨k-1, by omega⟩
  have h : (∑ i, (z i - c) * p i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (z i - c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k
    · rw [if_pos hi]
      have hle : c ≤ z i := hz (show i ≤ ⟨k-1,by omega⟩ from Fin.le_def.mpr (by simp; omega))
      exact mul_le_of_le_one_right (sub_nonneg.mpr hle) (h1 i)
    · rw [if_neg hi]
      have hle : z i ≤ c := hz (show (⟨k-1,by omega⟩ : Fin d) ≤ i from Fin.le_def.mpr (by simp; omega))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (h0 i)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [ht, Finset.mul_sum] at h
  simp only [mul_one] at h
  exact (sub_le_sub_iff_right _).mp h

theorem spec_anti {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Antitone (spec A) := by
  intro i j hij
  rw [spec, dif_pos hA]
  exact hA.eigenvalues₀_antitone (Fin.le_def.mpr (Fin.le_def.mp hij))

private lemma change_basis_mass {d : ℕ} {u v : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (i : Fin d) :
    (∑ j, ‖star (u j) ⬝ᵥ v i‖ ^ 2) = 1 := by
  rw [parseval hu, ← self_re, hv]
  simp

theorem bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u v : Fin d → Fin d → ℂ}
    (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (k : ℕ) (hk : k ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), expect A (v i)) ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), spec A i := by
  by_cases hk0 : k = 0
  · simp [hk0]
  let S := Finset.univ.filter (fun i : Fin d => i.val < k)
  let p (j : Fin d) : ℝ := ∑ i ∈ S, ‖star (u j) ⬝ᵥ v i‖ ^ 2
  have h0 (j : Fin d) : 0 ≤ p j :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 (j : Fin d) : p j ≤ 1 := by
    calc
      p j ≤ ∑ i, ‖star (u j) ⬝ᵥ v i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ i, ‖star (v i) ⬝ᵥ u j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← conj_pair, norm_star]
      _ = 1 := change_basis_mass hv hu.1 j
  have ht : (∑ j, p j) = ∑ _i ∈ S, (1:ℝ) := by
    unfold p
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => change_basis_mass hu.1 hv i
  calc
    _ = ∑ j, spec A j * p j := by
      simp_rw [expansion hu]
      rw [Finset.sum_comm]
      simp only [p, S, Finset.mul_sum]
    _ ≤ _ := prefix_cap (spec A) p (spec_anti hA) h0 h1 k hk hk0 ht

end KWFan
namespace KW413Rank

lemma count {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ} (hO : O.IsHermitian) :
    (Finset.univ.filter fun i => hO.eigenvalues i ≠ 0).card = O.rank := by
  rw [hO.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

lemma unit_col {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ} (hO : O.IsHermitian) (j : Fin d) :
    (∑ i, ‖hO.eigenvectorUnitary i j‖ ^ 2) = 1 := by
  simp_rw [hO.eigenvectorUnitary_apply]
  rw [← EuclideanSpace.norm_sq_eq, hO.eigenvectorBasis.norm_eq_one, one_pow]

end KW413Rank

namespace KW413Sum

lemma bound_sharp {d : ℕ} (x a b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, |b i| ≤ 432 * Real.sqrt (t * (a i + t))) :
    |∑ i, x i * b i| ≤ 432 * Real.sqrt (t * ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) *
         ((∑ i, x i ^ 2 * a i) + t * ∑ i, x i ^ 2)) := by
  classical
  let s := Finset.univ.filter fun i => x i ≠ 0
  let f : Fin d → ℝ := fun i => x i * b i
  have hs : s ⊆ Finset.univ := Finset.filter_subset _ _
  have hz (i : Fin d) (hi : i ∈ Finset.univ) (hni : i ∉ s) : f i = 0 := by
    have hx : x i = 0 := by
      by_contra hn
      exact hni (Finset.mem_filter.mpr ⟨hi,hn⟩)
    simp [f,hx]
  have he : ∑ i ∈ s, f i = ∑ i, f i := Finset.sum_subset hs hz
  have he2 : ∑ i ∈ s, f i ^ 2 = ∑ i, f i ^ 2 := by
    apply Finset.sum_subset hs
    intro i hi hni
    rw [hz i hi hni]
    norm_num
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, he, he2] at cs
  have hterm (i : Fin d) : f i ^ 2 ≤ 432^2*t*(x i^2*a i + t*x i^2) := by
    have hu := pow_le_pow_left₀ (abs_nonneg (b i)) (hb i) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg ht (add_nonneg (ha i) ht))] at hu
    calc
      f i ^ 2 = x i ^ 2 * b i ^ 2 := mul_pow _ _ _
      _ ≤ x i ^ 2 * (432 ^ 2 * (t * (a i + t))) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by ring
  have hs2 : ∑ i, f i ^ 2 ≤ 432^2*t*((∑ i, x i^2*a i) + t*∑ i, x i^2) := by
    have ht_sum : t * ∑ i, x i ^ 2 = ∑ i, t * x i ^ 2 := by rw [Finset.mul_sum]
    rw [ht_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hn : 0 ≤ t * (s.card : ℝ) * ((∑ i, x i^2*a i) + t*∑ i, x i^2) := by
    have hsum : 0 ≤ ∑ i, x i^2*a i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (ha i)
    positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hn]
  calc
    _ ≤ (s.card : ℝ) * ∑ i, f i ^ 2 := cs
    _ ≤ (s.card : ℝ) * (432^2*t*((∑ i, x i^2*a i) + t*∑ i, x i^2)) :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    _ = _ := by ring

lemma bound {d : ℕ} (x a b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, |b i| ≤ 432 * Real.sqrt (t * (a i + t))) :
    |∑ i, x i * b i| ≤ 2 * 432 * Real.sqrt (t * ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) *
         ((∑ i, x i ^ 2 * a i) + t * ∑ i, x i ^ 2)) := by
  exact (bound_sharp x a b t ht ha hb).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end KW413Sum

namespace KW413Trace
variable {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ}

lemma expand (U : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (U * diagonal (fun i => (x i : ℂ)) * star U * A).trace.re =
    ∑ i, x i * (star (fun j => U j i) ⬝ᵥ A *ᵥ (fun j => U j i)).re := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1

lemma first (h : O.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    (O * A).trace.re = ∑ i, h.eigenvalues i *
      (star (fun j => h.eigenvectorUnitary j i) ⬝ᵥ A *ᵥ (fun j => h.eigenvectorUnitary j i)).re := by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact expand _ h.eigenvalues A

lemma second (h : O.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    (O * O * A).trace.re = ∑ i, h.eigenvalues i ^ 2 *
      (star (fun j => h.eigenvectorUnitary j i) ⬝ᵥ A *ᵥ (fun j => h.eigenvectorUnitary j i)).re := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply]
  have hx : (fun i => (RCLike.ofReal ∘ h.eigenvalues) i *
      (RCLike.ofReal ∘ h.eigenvalues) i : Fin d → ℂ) =
      fun i => ((h.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    ext1 i
    simp [pow_two]
  rw [hx]
  exact expand _ (fun i => h.eigenvalues i ^ 2) A

lemma squares (h : O.IsHermitian) :
    (O * O).trace.re = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose,
    show (↑h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * h.eigenvectorUnitary = 1 from
      h.eigenvectorUnitary.property.1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp [pow_two]
end KW413Trace

namespace SpecBeyondKW

open MixedCloning.Optimal

lemma kw413_single {d n : ℕ} {ρ R : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hrel : RelErr 432 n ρ R)
    (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) :
    |rtr (O * (R - ρ))| ≤ 432 *
      Real.sqrt ((d / n : ℝ) * O.rank * (rtr (O * O * ρ) + (d / n : ℝ) * rtr (O * O))) := by
  let u (i : Fin d) : Fin d → ℂ := fun j => hO.eigenvectorUnitary j i
  have hn (i : Fin d) : 0 ≤ expect ρ (u i) :=
    (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg (u i))).1
  have h := KW413Sum.bound_sharp hO.eigenvalues (fun i => expect ρ (u i))
    (fun i => expect (R - ρ) (u i)) (d / n) (by positivity) hn
    (fun i => hrel (u i) (KW413Rank.unit_col hO i))
  rw [KW413Rank.count hO] at h
  unfold rtr
  rw [KW413Trace.first hO, KW413Trace.second hO ρ, KW413Trace.squares hO]
  exact h

end SpecBeyondKW


namespace PCA
open Matrix
open scoped MatrixOrder

variable {d k n : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
  {u v : Fin d → Fin d → ℂ}

lemma head_tr (hu : IsOrderedEigenbasis A u) (k : ℕ) :
    rtr (topProj u k * A) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), spec A i := by
  rw [proj_tr]
  exact Finset.sum_congr rfl (fun i _ => KWCompress.eigen_expect hu i)

lemma tail_tr (ha : A.IsHermitian) (hu : IsOrderedEigenbasis A u) (k : ℕ) :
    rtr A - rtr (topProj u k * A) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec A i := by
  rw [head_tr hu, sub_eq_iff_eq_add, rtr, ← KWMeet.trace ha]
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => k ≤ i.val) (spec A)).symm

/-- Compare the selected subspace with the optimal one using just the
    difference of projectors as a single, outcome-dependent observable. -/
theorem loss (ha : A.PosSemidef) (hb : B.IsHermitian) (hr : RelErr 432 n A B)
    (hv : IsOrderedEigenbasis B v) (hu : IsOrderedEigenbasis A u) (hk : k ≤ d) :
    let X := rtr A - rtr (topProj v k * A)
    let Y := rtr A - rtr (topProj u k * A)
    let q := (k * d / n : ℝ)
    X - Y ≤ 432 * Real.sqrt (2 * q * (2 * (X + Y) + 4 * q)) := by
  intro X Y q
  let P := topProj v k
  let Q := topProj u k
  let O := P - Q
  have hp : P.IsHermitian := KWCompress.projHerm v k
  have hq : Q.IsHermitian := KWCompress.projHerm u k
  have pi : P * P = P := proj_sq hv k
  have qi : Q * Q = Q := proj_sq hu k
  have ho : O.IsHermitian := hp.sub hq
  have tv : rtr (Q*B) ≤ rtr (P*B) := by
    rw [show Q = topProj u k from rfl, proj_tr, show P = topProj v k from rfl,head_tr hv]
    exact KWFan.bound hb hv hu.1 k hk
  have hdiff : X - Y ≤ |rtr (O * (B - A))| := by
    apply le_trans _ (le_abs_self _)
    change (rtr A - rtr (P*A)) - (rtr A - rtr (Q*A)) ≤ rtr ((P-Q)*(B-A))
    simp only [sub_mul,mul_sub,rtr,Matrix.trace_sub,Complex.sub_re] at tv ⊢
    linarith only [tv]
  apply le_trans hdiff
  apply le_trans (kw413_single ha hr O ho)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have rp : P.rank = k := proj_rank hv hk
  have rq : Q.rank = k := proj_rank hu hk
  have hO : (O.rank : ℝ) ≤ (k : ℝ) + k := by
    exact_mod_cast (show O.rank ≤ k + k by simpa only [rp,rq] using rank_bound P Q)
  have ht := proj_error (A:=1) Matrix.PosSemidef.one hp hq pi qi
  simp only [Matrix.mul_one, rtr, ProjectorWitness.trace_projector hp pi,
    ProjectorWitness.trace_projector hq qi, rp,rq] at ht
  have he : rtr (O*O) ≤ 4*(k:ℝ) := by
    change ((P-Q)*(P-Q)).trace.re ≤ _
    linarith only [ht]
  have hy : rtr (O*O*A) ≤ 2*(X+Y) := comp_error ha hp hq pi qi
  have hn : 0 ≤ rtr (O*O*A) := square_pos ha ho
  have hz : 0 ≤ rtr (O*O) := by simpa only [Matrix.mul_one] using square_pos Matrix.PosSemidef.one ho
  have hd : 0 ≤ (d/n:ℝ) := by positivity
  have h₁ : (d/n:ℝ) * O.rank ≤ 2*q := by
    refine (mul_le_mul_of_nonneg_left hO hd).trans_eq ?_
    unfold q
    ring
  have h₂ : (d/n:ℝ)*rtr (O*O) ≤ 4*q := by
    refine (mul_le_mul_of_nonneg_left he hd).trans_eq ?_
    unfold q
    ring
  exact mul_le_mul h₁ (add_le_add hy h₂) (add_nonneg hn (mul_nonneg hd hz)) (by unfold q; positivity)
end PCA


namespace PCA
open Matrix
open scoped ComplexConjugate

/-- For the selected eigenvectors, multiplication on either side yields the
    spectral truncation. Only an upper rank bound holds if eigenvalues vanish. -/
theorem selected {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}
    (hb : B.IsHermitian) (hv : IsOrderedEigenbasis B v) (k : ℕ) (hk : k ≤ d) :
    let P := topProj v k
    P * B = topPart B v k ∧ B * P = topPart B v k ∧
      (topPart B v k).IsHermitian ∧ (topPart B v k).rank ≤ k := by
  have hright : B * topProj v k = topPart B v k := by
    rw [topProj, topPart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    have h := congrFun (hv.2 i) a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure,
      ← mul_assoc, ← Finset.sum_mul, h]
  have ht : (topPart B v k).IsHermitian := by
    rw [Matrix.IsHermitian, topPart, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    simp [Matrix.conjTranspose_apply, MixedCloning.Optimal.pure, mul_comm, mul_left_comm, mul_assoc]
  have hleft : topProj v k * B = topPart B v k := by
    simpa only [Matrix.conjTranspose_mul, KWCompress.projHerm, hb.eq, ht.eq] using
      congrArg Matrix.conjTranspose hright
  refine ⟨hleft, hright, ht, ?_⟩
  rw [← hleft]
  exact (Matrix.rank_mul_le_left _ _).trans_eq (proj_rank hv hk)

end PCA


namespace PCA

open Matrix

/-- The trace of a positive matrix against a Hermitian involution is bounded
    by its trace. Apply positivity after conjugating by the complement. -/
private lemma sign_trace {d : ℕ} {S C : Matrix (Fin d) (Fin d) ℂ}
    (hs : S.IsHermitian) (hi : S * S = 1) (hc : C.PosSemidef) :
    rtr (S * C) ≤ rtr C := by
  have hsq : (1 - S) * (1 - S) = (1 - S) + (1 - S) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hi]
    abel
  have hpos := hc.mul_mul_conjTranspose_same (1 - S)
  rw [conjTranspose_sub, conjTranspose_one, hs.eq] at hpos
  have htrace : 0 ≤ ((1 - S) * C * (1 - S)).trace.re := by
    rw [← KWMeet.trace hpos.isHermitian]
    exact Finset.sum_nonneg fun i _ => KWMeet.nonneg hpos i
  rw [trace_mul_cycle, hsq, add_mul, trace_add, Complex.add_re, sub_mul, one_mul,
    trace_sub, Complex.sub_re] at htrace
  unfold rtr
  linarith

/-- Keep the positive residual on the complementary subspace. The only
    remaining error is tested against the part of the sign meeting P. -/
theorem residual {d : ℕ} {A B P T S : Matrix (Fin d) (Fin d) ℂ}
    (ha : A.PosSemidef) (hs : S.IsHermitian) (hi : S * S = 1)
    (hp : P.IsHermitian) (pi : P * P = P) (he : P * B = T) (hf : B * P = T) :
    rtr (S * (A - T)) ≤ rtr A - rtr (P * A) + |rtr ((S - (1 - P) * S * (1 - P)) * (B - A))| := by
  let Z := 1 - P
  have hz : Z * Z = Z := by
    unfold Z
    rw [sub_mul, one_mul, mul_sub, mul_one, pi, sub_self, sub_zero]
  have hza : (Z * A * Z).PosSemidef := by
    have h := ha.mul_mul_conjTranspose_same Z
    rwa [show Zᴴ = Z by simp only [Z, conjTranspose_sub, conjTranspose_one, hp.eq]] at h
  have hzt : rtr (Z * A * Z) = rtr A - rtr (P * A) := by
    unfold rtr
    rw [trace_mul_cycle, hz]
    simp only [Z, sub_mul, one_mul, trace_sub, Complex.sub_re]
  have hzb : Z * B * Z = B - T := by
    have ht : T * P = T := by rw [← hf, mul_assoc, pi]
    unfold Z
    rw [sub_mul, one_mul, he, mul_sub, mul_one, sub_mul, hf, ht, sub_self, sub_zero]
  have decomp : A - T = Z * A * Z - (B - A) + Z * (B - A) * Z := by
    rw [mul_sub Z B A, sub_mul (Z * B) (Z * A) Z, hzb]
    abel
  have rot : rtr (S * (Z * (B - A) * Z)) = rtr (Z * S * Z * (B - A)) := by
    unfold rtr
    rw [← mul_assoc S, trace_mul_cycle, ← mul_assoc]
  have bound := sign_trace hs hi hza
  rw [hzt] at bound
  have exact_error : rtr (S * (A - T)) =
      rtr (S * (Z * A * Z)) - rtr ((S - Z * S * Z) * (B - A)) := by
    rw [decomp, mul_add, mul_sub S, sub_mul S (Z * S * Z) (B - A)]
    unfold rtr at rot ⊢
    rw [trace_add, trace_sub, trace_sub, Complex.add_re, Complex.sub_re, Complex.sub_re, rot]
    ring
  rw [exact_error, sub_eq_add_neg]
  exact add_le_add bound (neg_le_abs _)

end PCA


namespace PCA

open scoped MatrixOrder

theorem contract {d k : ℕ} {A P S : Matrix (Fin d) (Fin d) ℂ}
    (ha : A.PosSemidef) (hs : S.IsHermitian) (hi : S * S = 1) (hp : P.IsHermitian)
    (pi : P * P = P) (hr : P.rank = k) :
    let O := S - (1 - P) * S * (1 - P)
    O.rank ≤ k + k ∧ rtr (O * O * A) ≤ 4 * rtr A ∧ rtr (O * O) ≤ 4 * (k : ℝ) := by
  intro O
  have h₁ (X : Matrix (Fin d) (Fin d) ℂ) : P * (P * X) = P * X := by
    rw [← mul_assoc, pi]
  have h₂ (X : Matrix (Fin d) (Fin d) ℂ) : S * (S * X) = X := by
    rw [← mul_assoc, hi, one_mul]
  have hsq : O * O = S * P * S + P - P * S * P * (P * S * P) := by
    unfold O
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, h₁, h₂, pi, hi]
    abel
  have ht : (P * S * P).IsHermitian := by
    change (P * S * P)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, hp.eq, hs.eq, mul_assoc]
  have hu : (S * P * S).IsHermitian := by
    change (S * P * S)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, hs.eq, hp.eq, mul_assoc]
  have hui : S * P * S * (S * P * S) = S * P * S := by simp only [mul_assoc, h₂, h₁]
  have hle (Q : Matrix (Fin d) (Fin d) ℂ) (hq : Q.IsHermitian) (qi : Q * Q = Q) :
      rtr (Q * A) ≤ rtr A := by
    have hz := square_pos ha (isHermitian_one.sub hq)
    have hqq : (1 - Q) * (1 - Q) = 1 - Q := by
      rw [mul_sub, mul_one, sub_mul, one_mul, qi, sub_self, sub_zero]
    rw [hqq, sub_mul, one_mul, rtr, trace_sub, Complex.sub_re] at hz
    exact sub_nonneg.mp hz
  refine ⟨?_, ?_, ?_⟩
  · have hform : O = P * S - (P - 1) * S * P := by
      unfold O
      noncomm_ring
    rw [hform]
    refine (rank_bound _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (Matrix.rank_mul_le_left _ _).trans hr.le
    · exact (Matrix.rank_mul_le_right _ _).trans hr.le
  · have hz := square_pos ha ht
    have hn : 0 ≤ rtr A := (Complex.nonneg_iff.mp ha.trace_nonneg).1
    rw [hsq, sub_mul, add_mul]
    have hpa := hle P hp pi
    have hua := hle _ hu hui
    simp only [rtr, trace_add, trace_sub, Complex.sub_re, Complex.add_re] at *
    linarith only [hn, hpa, hua, hz]
  · have hz := square_pos (A := (1 : Matrix (Fin d) (Fin d) ℂ)) PosSemidef.one ht
    rw [mul_one] at hz
    have htr := ProjectorWitness.trace_projector hp pi
    rw [hr] at htr
    rw [hsq, rtr, trace_sub, trace_add, trace_mul_cycle S P S, hi, one_mul,
      Complex.sub_re, Complex.add_re, htr]
    unfold rtr at hz
    linarith only [hz, Nat.cast_nonneg (α := ℝ) k]

end PCA


namespace PCA
open Matrix
variable {d n k : ℕ} {A B P O : Matrix (Fin d) (Fin d) ℂ}

lemma rough (q : ℝ) (hq : 0 ≤ q) :
    432 * Real.sqrt (2 * q * (4 + 4*q)) ≤ 1296 * Real.sqrt q + 1296 * q := by
  have h : Real.sqrt (2 * q * (4 + 4*q)) ≤ 3 * (Real.sqrt q + q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [Real.sq_sqrt hq, hq, sq_nonneg q,
      mul_nonneg (Real.sqrt_nonneg q) hq]
  linarith only [h]

lemma estimate (ha : QAlgorithms.IsDensityMatrix A) (hr : RelErr 432 n A B)
    (ho : O.IsHermitian) (hrk : O.rank ≤ k+k)
    (hw : rtr (O*O*A) ≤ 4*rtr A) (ht : rtr (O*O) ≤ 4*(k:ℝ)) :
    let q := (k * d / n : ℝ)
    |rtr (O * (B - A))| ≤ 1296 * Real.sqrt q + 1296 * q := by
  intro q
  apply le_trans (kw413_single ha.1 hr O ho)
  apply le_trans _ (rough q (by unfold q; positivity))
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have h₀ : 0 ≤ (d/n:ℝ) := by positivity
  have h₁ : (d/n:ℝ) * O.rank ≤ 2*q := by
    have h : (O.rank:ℝ) ≤ (k:ℝ) + k := by exact_mod_cast hrk
    refine (mul_le_mul_of_nonneg_left h h₀).trans_eq ?_
    unfold q
    ring
  have h₂ : (d/n:ℝ)*rtr (O*O) ≤ 4*q := by
    refine (mul_le_mul_of_nonneg_left ht h₀).trans_eq ?_
    unfold q
    ring
  have hz : 0 ≤ rtr (O*O) := by simpa only [Matrix.mul_one] using square_pos Matrix.PosSemidef.one ho
  rw [show rtr A = 1 by rw [rtr,ha.2,Complex.one_re],mul_one] at hw
  exact mul_le_mul h₁ (add_le_add hw h₂) (add_nonneg (square_pos ha.1 ho) (mul_nonneg h₀ hz))
    (by unfold q; positivity)

lemma upper_one (ha : QAlgorithms.IsDensityMatrix A) (hp : P.IsHermitian) (pi : P*P=P) :
    rtr A - rtr (P*A) ≤ 1 := by
  have h := square_pos ha.1 hp
  rw [pi] at h
  rw [show rtr A = 1 by rw [rtr,ha.2,Complex.one_re]]
  exact sub_le_self _ h

theorem trace_pca (ha : QAlgorithms.IsDensityMatrix A) (hb : B.IsHermitian) (hr : RelErr 432 n A B)
    {v : Fin d → Fin d → ℂ} (hv : IsOrderedEigenbasis B v) (hk : k ≤ d) :
    (topPart B v k).rank ≤ k ∧
    traceDist A (topPart B v k) ≤
      (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec A i +
        1296 * Real.sqrt (k * d / n) + 1296 * (k * d / n) := by
  obtain ⟨u,hu⟩ := KWMeet.basis ha.1.isHermitian
  let P := topProj v k
  let Q := topProj u k
  let T := topPart B v k
  let q := (k*d/n:ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hp : P.IsHermitian := KWCompress.projHerm v k
  have pi : P*P=P := proj_sq hv k
  obtain ⟨he,hf,ht,htk⟩ := selected hb hv k hk
  refine ⟨htk, ?_⟩
  have haT : (A-T).IsHermitian := ha.1.isHermitian.sub ht
  obtain ⟨S,hs,hi,_,hsign⟩ := ProjectorWitness.sign_matrix haT
    (P:=1) isHermitian_one (one_mul _)
  have hsign' : traceNorm (A-T) = rtr (S*(A-T)) := by
    rw [traceNorm, ProjectorWitness.singular_sum, rtr,hsign]
  have hres := residual ha.1 hs hi hp pi he hf
  let O := S - (1-P)*S*(1-P)
  have ho : O.IsHermitian := by
    change (S - (1-P)*S*(1-P))ᴴ = S - (1-P)*S*(1-P)
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_one, hp.eq, hs.eq, Matrix.mul_assoc]
  obtain ⟨hrk,hw,ht'⟩ := contract ha.1 hs hi hp pi (proj_rank hv hk)
  have hobs := estimate ha hr ho hrk hw ht'
  have hx := upper_one ha hp pi
  have hy := upper_one ha (P:=Q) (KWCompress.projHerm u k) (proj_sq hu k)
  have hd : rtr A - rtr (P*A) - (rtr A - rtr (Q*A)) ≤
      1296 * Real.sqrt q + 1296 * q := by
    apply le_trans (loss ha.1 hb hr hv hu hk)
    apply le_trans _ (rough q hq)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 2 * (rtr A - rtr (P * A) + (rtr A - rtr (Q * A))) + 4*q ≤ 4+4*q
    linarith only [hx,hy]
  rw [← tail_tr ha.1.isHermitian hu k, traceDist, hsign']
  change 1/2 * rtr (S*(A-T)) ≤ 1/2*(rtr A - rtr (Q*A)) + 1296*Real.sqrt q + 1296*q
  change rtr (S*(A-T)) ≤ rtr A - rtr (P*A) + |rtr (O*(B-A))| at hres
  change |rtr (O*(B-A))| ≤ 1296 * Real.sqrt q + 1296 * q at hobs
  linarith only [hd,hobs,hres]
end PCA


theorem solution :
    (∃ K : ℝ, 0 < K ∧ ∀ (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        traceDist ρ (topPart (mixEst n p.2) v k) ≤
          (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i + K * Real.sqrt (k * d / n) + K * (k * d / n)} ≥
        ENNReal.ofReal 0.99) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d r n : ℕ) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → C₀ * k * d / ε ^ 2 ≤ n →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        (topPart (mixEst n p.2) v k).rank ≤ k ∧
          traceDist ρ (topPart (mixEst n p.2) v k) ≤ (1 / 2 : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i + ε} ≥
        ENNReal.ofReal 0.99) := by
  constructor
  · refine ⟨1296, by norm_num, ?_⟩
    intro d r n hn hrd ρ hρ ψ hψ k _ hk
    refine le_trans (theorem_4_8 d r n hn hrd ρ hρ ψ hψ) (measure_mono ?_)
    intro p hp v hv
    exact (PCA.trace_pca hρ (kw_estimator_selfadjoint n p.2) hp hv hk).2
  · refine ⟨2592 ^ 2, by norm_num, ?_⟩
    intro d r n hrd ρ hρ ψ hψ k hk1 hk ε he he1 hbd
    obtain ⟨hn,hlim⟩ := PCA.sample (K:=2592) (by norm_num) hk1 hk he hbd
    refine le_trans (theorem_4_8 d r n hn hrd ρ hρ ψ hψ) (measure_mono ?_)
    intro p hp v hv
    obtain ⟨hr,hd⟩ := PCA.trace_pca hρ (kw_estimator_selfadjoint n p.2) hp hv hk
    refine ⟨hr, hd.trans ?_⟩
    let q := (k*d/n:ℝ)
    have hq : 0 ≤ q := by unfold q; positivity
    have hs : Real.sqrt q ≤ 1 := by
      change 2592 * Real.sqrt q ≤ ε at hlim
      linarith only [he1,hlim]
    have h : q ≤ Real.sqrt q := by
      calc
        _ = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq).symm
        _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) hs
    rw [add_assoc]
    apply add_le_add le_rfl
    change 1296 * Real.sqrt q + 1296 * q ≤ ε
    change 2592 * Real.sqrt q ≤ ε at hlim
    linarith only [hlim,h]
