-- Prove2me | solution 1 for SpecBeyondKW.corollary_4_13
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T17:26:28.212882+00:00
-- url     : https://prove2.me/submissions/9b52776a-e1c7-47ff-a5b2-c7f72c5bb109

import Mathlib
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

/- Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, pp. 30, 34–35.
Iris Ye formalized the statements on Prove2Me. We import the proved
Theorem 4.8 (bhiaibogf, 1185d498-9389-45fc-9a14-33841afa12c0).
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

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

/-- Compress the sign to the range of P. O² = P and rank O = rank P,
and the single observable realizes the trace norm of the compression. -/
theorem witness (hE : E.IsHermitian) (hP : P.IsHermitian) (hid : P * P = P) :
    ∃ O : Mat d, O.IsHermitian ∧ O * O = P ∧ O.rank = P.rank ∧
      (∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self (P * E * P)).eigenvalues i)) =
      (O * E).trace.re := by
  let B := P * E * P
  have hB : B.IsHermitian := by
    change (P*E*P)ᴴ = P*E*P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP.eq, hE.eq, Matrix.mul_assoc]
  have hPB : P * B = B := by
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hid]
  obtain ⟨S,hS,hSS,hPS,habs⟩ := sign_matrix hB hP hPB
  let O := S * P
  have hO : O.IsHermitian := by
    change (S * P)ᴴ = S * P
    rw [Matrix.conjTranspose_mul,hP.eq,hS.eq,hPS]
  have hPO : P * O = O := by
    unfold O
    rw [← Matrix.mul_assoc,hPS,Matrix.mul_assoc,hid]
  have hOO : O * O = P := by
    calc
      _ = S * (P * O) := Matrix.mul_assoc S P O
      _ = S * O := by rw [hPO]
      _ = P := by unfold O; rw [← Matrix.mul_assoc,hSS,Matrix.one_mul]
  have hrank : O.rank = P.rank := by
    refine le_antisymm (Matrix.rank_mul_le_right S P) ?_
    exact (congrArg Matrix.rank hOO.symm).trans_le (Matrix.rank_mul_le_left _ _)
  refine ⟨O,hO,hOO,hrank,?_⟩
  have htr : (S * B).trace = (O * E).trace := by
    calc
      _ = (O * E * P).trace := by simp only [O,B,Matrix.mul_assoc]
      _ = (P * (O * E)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc,hPO]
  rw [singular_sum]
  change (CFC.sqrt (Bᴴ * B)).trace.re = _
  rw [← habs,htr]

end
end ProjectorWitness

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
    Matrix.one_apply, hij, eq_comm, mul_comm]

/-- For each P, a single observable realizes the compressed trace norm,
with the same rank as P and square exactly P. -/
theorem sign_bound_432 {d n : ℕ} {ρ E : Matrix (Fin d) (Fin d) ℂ}
    (hE : E.IsHermitian)
    (hobs : ∀ O : Matrix (Fin d) (Fin d) ℂ, O.IsHermitian →
      |rtr (O * E)| ≤ 432 *
        Real.sqrt ((d / n : ℝ) * O.rank * (rtr (O * O * ρ) + (d / n : ℝ) * rtr (O * O))))
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : IsProjector P) :
    traceNorm (P * E * P) ≤ 432 *
      Real.sqrt ((d / n : ℝ) * P.rank * (rtr (P * ρ) + (d / n : ℝ) * P.rank)) := by
  obtain ⟨O,hO,hOO,hRank,hTrace⟩ := ProjectorWitness.witness hE hP.1 hP.2
  have ht : rtr P = (P.rank : ℝ) := ProjectorWitness.trace_projector hP.1 hP.2
  have h := hobs O hO
  rw [hOO,hRank,ht] at h
  have he : traceNorm (P * E * P) = rtr (O * E) := hTrace
  exact he.le.trans ((le_abs_self _).trans h)

end SpecBeyondKW

open SpecBeyondKW MixedCloning.Optimal

theorem solution (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | ∀ P : Matrix (Fin d) (Fin d) ℂ, IsProjector P →
      traceNorm (P * (mixEst n p.2 - ρ) * P) ≤ 4 * 432 *
        Real.sqrt ((d / n : ℝ) * P.rank * (rtr (P * ρ) + (d / n : ℝ) * P.rank))} ≥
      ENNReal.ofReal 0.99 := by
  refine le_trans (theorem_4_8 d r n hn hrd ρ hρ ψ₀ hψ₀) (measure_mono ?_)
  intro p hp P hP
  have hE := (kw_estimator_selfadjoint n p.2).sub hρ.1.isHermitian
  exact le_trans (sign_bound_432 (n := n) (ρ := ρ) hE (kw413_single hρ.1 hp) P hP)
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
