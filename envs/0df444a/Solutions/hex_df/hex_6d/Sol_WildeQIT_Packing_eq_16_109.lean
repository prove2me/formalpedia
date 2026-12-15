-- Prove2me | solution 1 for WildeQIT.Packing.eq_16_109
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:10:00.542577+00:00
-- url     : https://prove2.me/submissions/4d53d4e8-7ac3-4742-a64f-04d2129dfbd5

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_61.hex_a8.Def_WildeQIT_Packing_expectedState
import Definitions.hex_14.hex_f6.Def_WildeQIT_Packing_IsPOVM
import Definitions.hex_0f.hex_38.Def_WildeQIT_Packing_codeProb
import Definitions.hex_b6.hex_96.Def_WildeQIT_Packing_seqDecodeSuccess
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace PackAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]

lemma le_sqrt_self (S : Matrix n n ℂ) (h0 : 0 ≤ S) (h1 : S ≤ 1) : S ≤ CFC.sqrt S := by
  set q := CFC.sqrt S with hq
  have hq0 : 0 ≤ q := CFC.sqrt_nonneg S
  have hqq : q * q = S := CFC.sqrt_mul_sqrt_self S h0
  have hq1 : q ≤ 1 := by
    have := CFC.sqrt_le_sqrt S 1 h1
    rwa [CFC.sqrt_one] at this
  set r := CFC.sqrt q
  have hr : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg q)
  have hrr : r * r = q := CFC.sqrt_mul_sqrt_self q hq0
  have h2 : 0 ≤ star r * (1 - q) * r := star_left_conjugate_nonneg (sub_nonneg.mpr hq1) r
  rw [hr.star_eq] at h2
  have h3 : r * (1 - q) * r = q - S := by
    rw [← hqq, ← hrr]; noncomm_ring
  rw [h3] at h2
  exact sub_nonneg.mp h2

lemma hayashi_nagaoka (S T R : Matrix n n ℂ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hT : 0 ≤ T)
    (hR : IsSelfAdjoint R) (hRZ : R * CFC.sqrt (S + T) = 1) (hZR : CFC.sqrt (S + T) * R = 1) :
    1 - R * S * R ≤ 2 * (1 - S) + 4 * T := by
  set Z := CFC.sqrt (S + T) with hZdef
  have hST : 0 ≤ S + T := add_nonneg hS0 hT
  have hZZ : Z * Z = S + T := CFC.sqrt_mul_sqrt_self _ hST
  have hSZ : S ≤ Z := by
    refine (le_sqrt_self S hS0 hS1).trans ?_
    exact CFC.sqrt_le_sqrt S (S + T) (le_add_of_nonneg_right hT)
  have e1 : 1 - R * S * R = R * T * R := by
    have : R * (Z * Z) * R = 1 := by
      calc R * (Z * Z) * R = (R * Z) * (Z * R) := by noncomm_ring
        _ = 1 := by rw [hRZ, hZR, one_mul]
    rw [hZZ] at this
    rw [← this]; noncomm_ring
  have hRm : IsSelfAdjoint (R - 1) := hR.sub (IsSelfAdjoint.one _)
  have h2R : IsSelfAdjoint (2 - R) := (IsSelfAdjoint.ofNat 2).sub hR
  have s3 : R * T * R ≤ 2 * T + 2 * ((R - 1) * T * (R - 1)) := by
    have h := star_left_conjugate_nonneg hT (2 - R)
    rw [h2R.star_eq] at h
    rw [← sub_nonneg]
    have : 2 * T + 2 * ((R - 1) * T * (R - 1)) - R * T * R = (2 - R) * T * (2 - R) := by
      noncomm_ring
    rw [this]; exact h
  have s4 : (R - 1) * T * (R - 1) ≤ (R - 1) * (Z * Z) * (R - 1) := by
    rw [hZZ]
    exact hRm.conjugate_le_conjugate (le_add_of_nonneg_left hS0)
  have s5 : (R - 1) * (Z * Z) * (R - 1) = 1 - 2 * Z + (S + T) := by
    rw [← hZZ]
    calc (R - 1) * (Z * Z) * (R - 1) = (R * Z - Z) * (Z * R - Z) := by noncomm_ring
      _ = 1 - 2 * Z + Z * Z := by rw [hRZ, hZR]; noncomm_ring
  rw [e1]
  calc R * T * R ≤ 2 * T + 2 * ((R - 1) * T * (R - 1)) := s3
    _ ≤ 2 * T + 2 * (1 - 2 * Z + (S + T)) := by
        rw [← s5]
        have := s4
        rw [← sub_nonneg] at this ⊢
        have e : 2 * T + 2 * ((R - 1) * (Z * Z) * (R - 1)) - (2 * T + 2 * ((R - 1) * T * (R - 1)))
          = ((R - 1) * (Z * Z) * (R - 1) - (R - 1) * T * (R - 1)) + ((R - 1) * (Z * Z) * (R - 1) - (R - 1) * T * (R - 1)) := by
          noncomm_ring
        rw [e]; exact add_nonneg this this
    _ ≤ 2 * (1 - S) + 4 * T := by
        rw [← sub_nonneg]
        have e : 2 * (1 - S) + 4 * T - (2 * T + 2 * (1 - 2 * Z + (S + T))) = ((Z - S) + (Z - S)) + ((Z - S) + (Z - S)) := by
          noncomm_ring
        rw [e]
        have := sub_nonneg.mpr hSZ
        exact add_nonneg (add_nonneg this this) (add_nonneg this this)


lemma re_nonneg_of_psd {A : Matrix n n ℂ} (h : 0 ≤ A) : 0 ≤ A.trace.re := by
  have := (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma trace_mono {A B σ : Matrix n n ℂ} (hAB : A ≤ B) (hσ : 0 ≤ σ) :
    (A * σ).trace.re ≤ (B * σ).trace.re := by
  set r := CFC.sqrt σ
  have hr : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ)
  have hrr : r * r = σ := CFC.sqrt_mul_sqrt_self σ hσ
  have h := star_left_conjugate_nonneg (sub_nonneg.mpr hAB) r
  rw [hr.star_eq] at h
  have h2 := re_nonneg_of_psd h
  have e : (r * (B - A) * r).trace = (B * σ).trace - (A * σ).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hrr, Matrix.sub_mul, trace_sub]
  rw [e, Complex.sub_re] at h2
  linarith

lemma trace_nonneg_mul {A σ : Matrix n n ℂ} (hA : 0 ≤ A) (hσ : 0 ≤ σ) : 0 ≤ (A * σ).trace.re := by
  have := trace_mono hA hσ
  simpa using this

lemma proj_nonneg {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : 0 ≤ Q := by
  have h := star_mul_self_nonneg Q
  rwa [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq] at h

lemma proj_le_one {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : Q ≤ 1 := by
  have h := star_mul_self_nonneg (1 - Q)
  have hs : star (1 - Q) = 1 - Q := (IsSelfAdjoint.one _).sub hQ.isSelfAdjoint
  have hi : Q * Q = Q := hQ.isIdempotentElem.eq
  rw [hs] at h
  have e : (1 - Q) * (1 - Q) = 1 - Q := by
    calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hi]; abel
  rw [e] at h
  exact sub_nonneg.mp h

/-- the operator `Π Π_x Π` -/
lemma gamma_nonneg {P Q : Matrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    0 ≤ P * Q * P := by
  have h := star_left_conjugate_nonneg (proj_nonneg hQ) P
  rwa [hP.isSelfAdjoint.star_eq] at h

lemma gamma_le_one {P Q : Matrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q * P ≤ 1 := by
  have h1 := sub_nonneg.mpr (proj_le_one hP)
  have h2 := star_left_conjugate_nonneg (sub_nonneg.mpr (proj_le_one hQ)) P
  rw [hP.isSelfAdjoint.star_eq] at h2
  have hi : P * P = P := hP.isIdempotentElem.eq
  have e : 1 - P * Q * P = (1 - P) + P * (1 - Q) * P := by
    calc 1 - P * Q * P = (1 - P) + (P * P - P * Q * P) := by rw [hi]; abel
      _ = (1 - P) + P * (1 - Q) * P := by noncomm_ring
  rw [← sub_nonneg, e]
  exact add_nonneg h1 h2

/-- gentle-operator type bound -/
lemma gamma_trace_ge {P Q σ : Matrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hσ : 0 ≤ σ) (hσ1 : σ.trace = 1) (ε : ℝ) (hε0 : 0 < ε)
    (h1 : 1 - ε ≤ (P * σ).trace.re) (h2 : 1 - ε ≤ (Q * σ).trace.re) :
    1 - 2 * Real.sqrt ε ≤ (P * Q * P * σ).trace.re := by
  set s := Real.sqrt ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hε0
  have hss : s * s = ε := Real.mul_self_sqrt hε0.le
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hQs : star Q = Q := hQ.isSelfAdjoint.star_eq
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  set A := Q * P
  set B := Q * (1 - P)
  have hsA : star A = P * Q := by simp [A, star_mul, hPs, hQs]
  have hsB : star B = (1 - P) * Q := by simp [B, star_mul, hPs, hQs, star_sub]
  -- a = re Tr(A σ A*)
  have ha : (A * σ * star A).trace = (P * Q * P * σ).trace := by
    rw [hsA]
    calc (Q * P * σ * (P * Q)).trace = ((P * Q) * (Q * P * σ)).trace := by
          rw [trace_mul_comm]
      _ = (P * (Q * Q) * P * σ).trace := by congr 1; noncomm_ring
      _ = _ := by rw [hQQ]
  -- q(A+B) = Tr(Q σ)
  have hab : ((A + B) * σ * star (A + B)).trace = (Q * σ).trace := by
    have : A + B = Q := by simp only [A, B]; noncomm_ring
    rw [this, hQs, trace_mul_comm, ← Matrix.mul_assoc, hQQ]
  -- b ≤ ε
  have hb : (B * σ * star B).trace.re ≤ ε := by
    set Y := (1 - P) * σ * (1 - P)
    have hP1s : star (1 - P) = 1 - P := (IsSelfAdjoint.one _).sub hP.isSelfAdjoint
    have hY : 0 ≤ Y := by
      have := star_left_conjugate_nonneg hσ (1 - P); rwa [hP1s] at this
    have e1 : (B * σ * star B).trace = (Q * Y).trace := by
      rw [hsB]
      calc (Q * (1 - P) * σ * ((1 - P) * Q)).trace = ((Q * (1 - P) * σ * (1 - P)) * Q).trace := by
            congr 1; noncomm_ring
        _ = (Q * (Q * (1 - P) * σ * (1 - P))).trace := trace_mul_comm _ _
        _ = (Q * (Q * ((1 - P) * σ * (1 - P)))).trace := by congr 1; noncomm_ring
        _ = _ := by rw [← Matrix.mul_assoc, hQQ]
    have e2 : (Y).trace = 1 - (P * σ).trace := by
      have hPP1 : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hPP]; abel
      calc Y.trace = ((1 - P) * ((1 - P) * σ)).trace := by
            calc Y.trace = (((1 - P) * σ) * (1 - P)).trace := rfl
              _ = ((1 - P) * ((1 - P) * σ)).trace := trace_mul_comm _ _
        _ = ((1 - P) * σ).trace := by rw [← Matrix.mul_assoc, hPP1]
        _ = _ := by rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, hσ1]
    have := trace_mono (proj_le_one hQ) hY
    rw [Matrix.one_mul, e2, Complex.sub_re, Complex.one_re] at this
    rw [e1]; linarith
  -- nonneg of q(sA - B)
  have hq : 0 ≤ ((((s : ℂ) • A - B) * σ * star ((s : ℂ) • A - B))).trace.re := by
    apply re_nonneg_of_psd
    exact star_right_conjugate_nonneg hσ _
  have hqab : 0 ≤ 0 := le_refl _
  have expand1 : ((A + B) * σ * star (A + B)).trace.re = (A * σ * star A).trace.re
      + (B * σ * star B).trace.re + (A * σ * star B).trace.re + (B * σ * star A).trace.re := by
    rw [star_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [trace_add, Complex.add_re]; ring
  have expand2 : ((((s : ℂ) • A - B) * σ * star ((s : ℂ) • A - B))).trace.re = s * s * (A * σ * star A).trace.re
      + (B * σ * star B).trace.re - s * (A * σ * star B).trace.re - s * (B * σ * star A).trace.re := by
    rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [ha] at expand1 expand2
  rw [hab] at expand1
  have hb0 : 0 ≤ (B * σ * star B).trace.re := re_nonneg_of_psd (star_right_conjugate_nonneg hσ _)
  nlinarith [mul_pos hs0 hs0]
end PackAux

open WildeQIT WildeQIT.Packing

namespace PackAux2

lemma code_total {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (p : FinDist X) :
    ∑ c : ι → X, codeProb p c = 1 := by
  unfold codeProb
  rw [← Fintype.prod_sum (fun (_ : ι) (z : X) => p.prob z)]
  simp [p.sum_eq_one]

lemma code_nonneg {ι X : Type} [Fintype ι] [Fintype X] (p : FinDist X) (c : ι → X) :
    0 ≤ codeProb p c := Finset.prod_nonneg fun i _ => p.nonneg _

lemma code_pair {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (p : FinDist X) (m m' : ι) (hmm : m' ≠ m) (f : X → X → ℝ) :
    ∑ c : ι → X, codeProb p c * f (c m') (c m) = ∑ x, ∑ y, p.prob x * p.prob y * f x y := by
  classical
  let ind : X → X → ℝ := fun z w => if z = w then 1 else 0
  have hf : ∀ c : ι → X, f (c m') (c m) = ∑ x, ∑ y, ind (c m') x * ind (c m) y * f x y := by
    intro c
    simp [ind]
  let h : X → X → ι → X → ℝ := fun x y i z =>
    p.prob z * ((if i = m' then ind z x else 1) * (if i = m then ind z y else 1))
  have c1 : ∀ x y (c : ι → X), ∏ i, h x y i (c i) = codeProb p c * (ind (c m') x * ind (c m) y) := by
    intro x y c
    simp only [h, codeProb]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ m' (fun i => ind (c i) x),
      Finset.prod_ite_eq' Finset.univ m (fun i => ind (c i) y)]
    simp
  have c2 : ∀ x y i, ∑ z, h x y i z = (if i = m' then p.prob x else 1) * (if i = m then p.prob y else 1) := by
    intro x y i
    by_cases h1 : i = m'
    · have h2 : i ≠ m := h1 ▸ hmm
      simp [h, h1, ind, hmm]
    · by_cases h2 : i = m
      · subst h2; simp [h, Ne.symm hmm, ind]
      · simp [h, h1, h2, p.sum_eq_one]
  have c3 : ∀ x y, ∑ c : ι → X, codeProb p c * (ind (c m') x * ind (c m) y) = p.prob x * p.prob y := by
    intro x y
    simp_rw [← c1 x y]
    rw [← Fintype.prod_sum (h x y)]
    simp_rw [c2 x y]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  calc ∑ c : ι → X, codeProb p c * f (c m') (c m)
      = ∑ c : ι → X, ∑ x, ∑ y, codeProb p c * (ind (c m') x * ind (c m) y) * f x y := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hf c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ x, ∑ y, (∑ c : ι → X, codeProb p c * (ind (c m') x * ind (c m) y)) * f x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
    _ = _ := by simp_rw [c3]

end PackAux2


namespace PackAux3
variable {n : Type} [Fintype n] [DecidableEq n]

lemma re_nonneg_of_psd {A : Matrix n n ℂ} (h : 0 ≤ A) : 0 ≤ A.trace.re := by
  have := (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma bil_symm {ρ : Matrix n n ℂ} (hρ : IsSelfAdjoint ρ) (X Y : Matrix n n ℂ) :
    (X * ρ * star Y).trace.re = (Y * ρ * star X).trace.re := by
  have : star (X * ρ * star Y) = Y * ρ * star X := by
    simp [star_mul, hρ.star_eq, Matrix.mul_assoc]
  rw [← this]
  have h2 : (star (X * ρ * star Y)).trace = star (X * ρ * star Y).trace := Matrix.trace_conjTranspose _
  rw [h2]
  simp

lemma q_add {ρ : Matrix n n ℂ} (hρ : IsSelfAdjoint ρ) (X Y : Matrix n n ℂ) :
    ((X + Y) * ρ * star (X + Y)).trace.re = (X * ρ * star X).trace.re + (Y * ρ * star Y).trace.re
      + 2 * (X * ρ * star Y).trace.re := by
  have h := bil_symm hρ X Y
  rw [star_add]
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]
  linarith

/-- quantum union bound (linear form), inductive version -/
lemma union_aux (ρ : Matrix n n ℂ) (hρ : 0 ≤ ρ) : ∀ Ls : List (Matrix n n ℂ),
    (∀ P ∈ Ls, IsStarProjection P) →
    (1 / 2) * (ρ.trace.re - (Ls.prod * ρ * star Ls.prod).trace.re)
      + ((1 - Ls.prod) * ρ * star (1 - Ls.prod)).trace.re
      ≤ 2 * (Ls.map (fun P => ((1 - P) * ρ).trace.re)).sum := by
  have hρs : IsSelfAdjoint ρ := IsSelfAdjoint.of_nonneg hρ
  intro Ls
  induction Ls with
  | nil => intro _; simp
  | cons P Ls ih =>
    intro hPs
    have hP : IsStarProjection P := hPs P List.mem_cons_self
    have ih := ih fun R hR => hPs R (List.mem_cons_of_mem _ hR)
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    set Q := Ls.prod
    have hPst : star P = P := hP.isSelfAdjoint.star_eq
    have hPP : P * P = P := hP.isIdempotentElem.eq
    set Ph := 1 - P with hPh
    have hPhs : star Ph = Ph := by rw [hPh, star_sub, star_one, hPst]
    have hPPh : P * Ph = 0 := by rw [hPh, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    have hPhP : Ph * P = 0 := by rw [hPh, Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    have hPhPh : Ph * Ph = Ph := by
      calc Ph * Ph = Ph - P * Ph := by rw [hPh]; noncomm_ring
        _ = Ph := by rw [hPPh, sub_zero]
    set u := Ph * Q
    -- q(Q) = q(PQ) + q(u)
    have e1 : (Q * ρ * star Q).trace.re = (P * Q * ρ * star (P * Q)).trace.re + (u * ρ * star u).trace.re := by
      have hsplit : Q = P * Q + u := by simp only [u, hPh]; noncomm_ring
      have hcross : (P * Q * ρ * star u).trace.re = 0 := by
        have : (P * Q * ρ * star u).trace = (Ph * P * (Q * ρ * star Q)).trace := by
          simp only [u, star_mul, hPhs]
          rw [show P * Q * ρ * (star Q * Ph) = (P * Q * ρ * star Q) * Ph by noncomm_ring, trace_mul_comm]
          congr 1; noncomm_ring
        rw [this, hPhP, Matrix.zero_mul, trace_zero, Complex.zero_re]
      conv_lhs => rw [hsplit]
      rw [q_add hρs, hcross]; ring
    -- B(u, P) = 0
    have e2 : (u * ρ * star P).trace.re = 0 := by
      have : (u * ρ * star P).trace = (P * Ph * (Q * ρ)).trace := by
        simp only [u, hPst]
        rw [trace_mul_comm]; congr 1; noncomm_ring
      rw [this, hPPh, Matrix.zero_mul, trace_zero, Complex.zero_re]
    -- B(u, Q) = q(u)
    have e3 : (u * ρ * star Q).trace.re = (u * ρ * star u).trace.re := by
      have : (u * ρ * star u).trace = (u * ρ * star Q).trace := by
        simp only [u, star_mul, hPhs]
        rw [show Ph * Q * ρ * (star Q * Ph) = (Ph * Q * ρ * star Q) * Ph by noncomm_ring, trace_mul_comm]
        rw [show Ph * (Ph * Q * ρ * star Q) = (Ph * Ph) * Q * ρ * star Q by noncomm_ring, hPhPh]
      rw [this]
    -- q(1 - PQ) = q(1 - Q) + q(u) + 2 B(1-Q, u)
    have e4 : ((1 - P * Q) * ρ * star (1 - P * Q)).trace.re = ((1 - Q) * ρ * star (1 - Q)).trace.re
        + (u * ρ * star u).trace.re + 2 * ((1 - Q) * ρ * star u).trace.re := by
      have : 1 - P * Q = (1 - Q) + u := by simp only [u, hPh]; noncomm_ring
      rw [this, q_add hρs]
    -- B(1-Q, u) = B(u, Ph) - q(u)
    have e5 : ((1 - Q) * ρ * star u).trace.re = (u * ρ * star Ph).trace.re - (u * ρ * star u).trace.re := by
      rw [bil_symm hρs]
      have : u * ρ * star (1 - Q) = u * ρ * star Ph + u * ρ * star P - u * ρ * star Q := by
        rw [hPh, star_sub, star_sub, star_one]; noncomm_ring
      rw [this, trace_sub, trace_add, Complex.sub_re, Complex.add_re, e2, e3]; ring
    -- Cauchy-type
    have e6 : 0 ≤ ((u - (2:ℂ) • Ph) * ρ * star (u - (2:ℂ) • Ph)).trace.re :=
      re_nonneg_of_psd (star_right_conjugate_nonneg hρ _)
    have e6' : ((u - (2:ℂ) • Ph) * ρ * star (u - (2:ℂ) • Ph)).trace.re = (u * ρ * star u).trace.re
        + 4 * (Ph * ρ * star Ph).trace.re - 4 * (u * ρ * star Ph).trace.re := by
      have h := bil_symm hρs u Ph
      rw [star_sub, star_smul]
      have h2 : star (2 : ℂ) = 2 := by simp
      rw [h2]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
        Complex.sub_re, smul_eq_mul, Complex.mul_re]
      norm_num
      linarith
    have e7 : (Ph * ρ * star Ph).trace.re = ((1 - P) * ρ).trace.re := by
      rw [hPhs, trace_mul_comm, ← Matrix.mul_assoc, hPhPh]
    linarith
end PackAux3

namespace PackAux3
variable {n : Type} [Fintype n] [DecidableEq n]

lemma star_rev_prod (l : List (Matrix n n ℂ)) (hl : ∀ Q ∈ l, IsSelfAdjoint Q) :
    star l.reverse.prod = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one, star_mul,
      ih fun Q hQ => hl Q (List.mem_cons_of_mem _ hQ), (hl a List.mem_cons_self).star_eq,
      List.prod_cons]

lemma filter_map_sum {α : Type} (l : List α) (p : α → Bool) (g : α → ℝ) :
    ((l.filter p).map g).sum = (l.map (fun i => if p i then g i else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

end PackAux3

theorem solution {X n : Type} [Fintype X] [Fintype n] [DecidableEq n] {M : ℕ} (hM : 0 < M) (p : FinDist X) (σ : X → Matrix n n ℂ) (hσ : ∀ x, IsDensityOperator (σ x)) (P : Matrix n n ℂ) (Px : X → Matrix n n ℂ) (hP : IsStarProjection P) (hPx : ∀ x, IsStarProjection (Px x)) (ε D d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) (hd0 : 0 < d) (hdD : d < D) (h11 : ∀ x, 1 - ε ≤ (P * σ x).trace.re) (h12 : ∀ x, 1 - ε ≤ (Px x * σ x).trace.re) (h13 : ∀ x, (Px x).trace.re ≤ d) (h14 : (((1 / D : ℝ) : ℂ) • P - P * expectedState p σ * P).PosSemidef) : 1 - ∑ c : Fin M → X, codeProb p c * ((M : ℝ)⁻¹ * ∑ m, seqDecodeSuccess P Px c m (σ (c m))) ≤ 2 * Real.sqrt (ε + 2 * Real.sqrt ε + (M : ℝ) * d / D) + ε := by
  classical
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => Matrix.nonneg_iff_posSemidef.mpr (hσ x).1
  have hσ1 : ∀ x, (σ x).trace = 1 := fun x => (hσ x).2
  set s := Real.sqrt ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set Mr : ℝ := (M : ℝ) with hMr
  have hMr0 : 0 < Mr := by simp only [hMr]; exact_mod_cast hM
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hPP : P * P = P := hP.isIdempotentElem.eq
  -- β(x, y) = Tr(Π_x Π σ_y Π)
  have hβ : ∀ x, ∑ y, p.prob y * (Px x * (P * σ y * P)).trace.re ≤ d / D := by
    intro x
    set σb := expectedState p σ
    have e1 : (Px x * (P * σb * P)).trace.re = ∑ y, p.prob y * (Px x * (P * σ y * P)).trace.re := by
      simp only [σb, expectedState, Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum,
        Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have e2 : (Px x * (P * σb * P)).trace = ((P * σb * P) * Px x).trace := trace_mul_comm _ _
    have hle : P * σb * P ≤ ((1 / D : ℝ) : ℂ) • P := Matrix.le_iff.mpr h14
    have t1 := PackAux.trace_mono hle (PackAux.proj_nonneg (hPx x))
    have t2 := PackAux.trace_mono (PackAux.proj_le_one hP) (PackAux.proj_nonneg (hPx x))
    rw [Matrix.one_mul] at t2
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at t1
    rw [← e1, e2]
    have h13x := h13 x
    calc ((P * σb * P) * Px x).trace.re ≤ 1 / D * (P * Px x).trace.re := t1
      _ ≤ 1 / D * d := by gcongr; linarith
      _ = d / D := by ring
  have hpair : ∀ m i : Fin M, i ≠ m →
      ∑ c : Fin M → X, codeProb p c * (Px (c i) * (P * σ (c m) * P)).trace.re ≤ d / D := by
    intro m i him
    rw [PackAux2.code_pair p m i him (fun x y => (Px x * (P * σ y * P)).trace.re)]
    calc ∑ x, ∑ y, p.prob x * p.prob y * (Px x * (P * σ y * P)).trace.re
        = ∑ x, p.prob x * ∑ y, p.prob y * (Px x * (P * σ y * P)).trace.re := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
      _ ≤ ∑ x, p.prob x * (d / D) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hβ x) (p.nonneg x)
      _ = d / D := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  -- per code bound
  set β : (Fin M → X) → Fin M → Fin M → ℝ := fun c i m => (Px (c i) * (P * σ (c m) * P)).trace.re
    with hβdef
  have key : ∀ (c : Fin M → X) (m : Fin M),
      0 ≤ seqDecodeSuccess P Px c m (σ (c m)) ∧
      1 - seqDecodeSuccess P Px c m (σ (c m)) ≤ ε + 4 * (2 * s + ∑ i, if i < m then β c i m else 0) := by
    intro c m
    set ρ := P * σ (c m) * P with hρ
    have hρ0 : 0 ≤ ρ := by
      have := star_left_conjugate_nonneg (hσ0 (c m)) P; rwa [hPs] at this
    set L : List (Matrix n n ℂ) :=
      ((List.finRange M).filter (fun i => decide (i < m))).map (fun i => 1 - Px (c i)) with hL
    have hLproj : ∀ Q ∈ L, IsStarProjection Q := by
      intro Q hQ
      rw [hL, List.mem_map] at hQ
      obtain ⟨i, -, rfl⟩ := hQ
      exact (hPx (c i)).one_sub
    set Ls := Px (c m) :: L.reverse with hLs
    have hLsproj : ∀ Q ∈ Ls, IsStarProjection Q := by
      intro Q hQ
      rcases List.mem_cons.mp hQ with h | h
      · rw [h]; exact hPx _
      · exact hLproj Q (List.mem_reverse.mp h)
    have hstar : star Ls.prod = L.prod * Px (c m) := by
      rw [hLs, List.prod_cons, star_mul, PackAux3.star_rev_prod L fun Q hQ => (hLproj Q hQ).isSelfAdjoint,
        (hPx (c m)).isSelfAdjoint.star_eq]
    have hsucc : seqDecodeSuccess P Px c m (σ (c m)) = (Ls.prod * ρ * star Ls.prod).trace.re := by
      rw [hstar, hLs, List.prod_cons, hρ]
      simp only [seqDecodeSuccess, hL, Matrix.mul_assoc]
    have hU := PackAux3.union_aux ρ hρ0 Ls hLsproj
    have hq0 : 0 ≤ ((1 - Ls.prod) * ρ * star (1 - Ls.prod)).trace.re :=
      PackAux3.re_nonneg_of_psd (star_right_conjugate_nonneg hρ0 _)
    have hsum : (Ls.map (fun Q => ((1 - Q) * ρ).trace.re)).sum
        = ((1 - Px (c m)) * ρ).trace.re + ∑ i, if i < m then β c i m else 0 := by
      rw [hLs, List.map_cons, List.sum_cons, List.map_reverse, List.sum_reverse, hL, List.map_map]
      congr 1
      rw [PackAux3.filter_map_sum, Fin.sum_univ_def]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases h : i < m
      · simp [h, β, hρ]
      · simp [h]
    rw [hsum] at hU
    have hTρ : ρ.trace.re = (P * σ (c m)).trace.re := by
      rw [hρ, trace_mul_comm, ← Matrix.mul_assoc, hPP]
    have hTρ1 : ρ.trace.re ≤ 1 := by
      have := PackAux.trace_mono (PackAux.proj_le_one hP) (hσ0 (c m))
      rw [Matrix.one_mul, hσ1, Complex.one_re] at this
      linarith
    have hg := PackAux.gamma_trace_ge hP (hPx (c m)) (hσ0 (c m)) (hσ1 (c m)) ε hε0 (h11 _) (h12 _)
    have hPxρ : ((1 - Px (c m)) * ρ).trace.re = ρ.trace.re - (P * Px (c m) * P * σ (c m)).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re]
      congr 2
      rw [hρ]
      calc (Px (c m) * (P * σ (c m) * P)).trace = ((Px (c m) * P * σ (c m)) * P).trace := by
            congr 1; noncomm_ring
        _ = (P * (Px (c m) * P * σ (c m))).trace := trace_mul_comm _ _
        _ = _ := by congr 1; noncomm_ring
    have h11m := h11 (c m)
    constructor
    · rw [hsucc]; exact PackAux3.re_nonneg_of_psd (star_right_conjugate_nonneg hρ0 _)
    · rw [hsucc]
      have hsn : 0 ≤ ∑ i, if i < m then β c i m else 0 := by
        apply Finset.sum_nonneg; intro i _
        split_ifs
        · exact PackAux.trace_nonneg_mul (PackAux.proj_nonneg (hPx _)) hρ0
        · exact le_refl _
      nlinarith
  -- assembly
  set K := 1 - ε - 8 * s with hK
  set E : (Fin M → X) → ℝ := fun c => ∑ m, ∑ i, if i < m then β c i m else 0 with hE
  have hc : ∀ c : Fin M → X, K - 4 * Mr⁻¹ * E c ≤ Mr⁻¹ * ∑ m, seqDecodeSuccess P Px c m (σ (c m)) := by
    intro c
    have h1 : ∑ m : Fin M, (K - 4 * ∑ i, if i < m then β c i m else 0)
        ≤ ∑ m, seqDecodeSuccess P Px c m (σ (c m)) :=
      Finset.sum_le_sum fun m _ => by have := (key c m).2; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hMr0.le)
    have h3 : Mr⁻¹ * (↑(Fintype.card (Fin M)) * K - 4 * E c) = K - 4 * Mr⁻¹ * E c := by
      rw [Fintype.card_fin, ← hMr]; field_simp
    rw [h3] at h2
    exact h2
  have hEb : ∑ c : Fin M → X, codeProb p c * E c ≤ Mr * (Mr * (d / D)) := by
    have e : ∑ c : Fin M → X, codeProb p c * E c = ∑ m, ∑ i,
        ∑ c : Fin M → X, codeProb p c * (if i < m then β c i m else 0) := by
      simp only [hE, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    have hdD' : 0 ≤ d / D := by positivity
    calc ∑ m, ∑ i, ∑ c : Fin M → X, codeProb p c * (if i < m then β c i m else 0)
        ≤ ∑ m : Fin M, ∑ i : Fin M, d / D := Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum fun i _ => by
            by_cases h : i < m
            · simp only [h, if_true]; exact hpair m i (ne_of_lt h)
            · simp only [h, if_false, mul_zero, Finset.sum_const_zero]; exact hdD'
      _ = Mr * (Mr * (d / D)) := by simp [Finset.sum_const, Finset.card_univ, hMr]
  have htot := PackAux2.code_total (ι := Fin M) p
  set Y := ∑ c : Fin M → X, codeProb p c * (Mr⁻¹ * ∑ m, seqDecodeSuccess P Px c m (σ (c m))) with hY
  have hlin : K - 4 * Mr * d / D ≤ Y := by
    calc K - 4 * Mr * d / D
        = K * 1 - 4 * Mr⁻¹ * (Mr * (Mr * (d / D))) := by field_simp
      _ ≤ K * (∑ c : Fin M → X, codeProb p c) - 4 * Mr⁻¹ * ∑ c : Fin M → X, codeProb p c * E c := by
          rw [htot]
          have : 0 ≤ 4 * Mr⁻¹ := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hEb this]
      _ = ∑ c : Fin M → X, codeProb p c * (K - 4 * Mr⁻¹ * E c) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_; ring
      _ ≤ Y := Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (hc c) (PackAux2.code_nonneg p c)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun c _ => mul_nonneg (PackAux2.code_nonneg p c)
    (mul_nonneg (inv_nonneg.mpr hMr0.le) (Finset.sum_nonneg fun m _ => (key c m).1))
  set x := ε + 2 * s + Mr * d / D with hx
  have hx0 : 0 ≤ x := by positivity
  set r := Real.sqrt x with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r * r = x := Real.mul_self_sqrt hx0
  have hlin' : 1 - Y ≤ ε + 4 * x := by
    have : 4 * Mr * d / D = 4 * (Mr * d / D) := by ring
    rw [hK] at hlin
    nlinarith
  by_cases h : 1 ≤ 2 * r
  · linarith
  · push_neg at h
    nlinarith
