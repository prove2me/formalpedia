-- Prove2me | solution 1 for PDPCPolar.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:50.046174+00:00
-- url     : https://prove2.me/submissions/3c4ef657-1f52-46e3-a044-85c02c5bc9c5

import Mathlib
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic

open Matrix
open scoped ComplexOrder

open PDPCPolar
namespace L1Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma msqrt_sa (A : Matrix ι ι ℂ) : IsSelfAdjoint (msqrt A) := cfc_predicate _ _

lemma msqrt_ct (A : Matrix ι ι ℂ) : (msqrt A)ᴴ = msqrt A := (msqrt_sa A).star_eq

lemma spec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : ∀ x ∈ spectrum ℝ A, 0 ≤ x := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_nonneg i

lemma msqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : msqrt A * msqrt A = A := by
  unfold msqrt
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  have hsa : IsSelfAdjoint A := hA.isHermitian
  conv_rhs => rw [← cfc_id' ℝ A hsa]
  apply cfc_congr
  intro x hx
  exact Real.mul_self_sqrt (spec_nonneg hA x hx)

lemma trace_mul_psd_nonneg {P Q : Matrix ι ι ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  have h1 : P * Q = msqrt P * (msqrt P * Q) := by rw [← mul_assoc, msqrt_mul_self hP]
  rw [h1, Matrix.trace_mul_comm]
  have hpsd : (msqrt P * Q * msqrt P).PosSemidef := by
    have := hQ.mul_mul_conjTranspose_same (msqrt P)
    rwa [msqrt_ct] at this
  have h2 := (Complex.le_def.mp hpsd.trace_nonneg).1
  simpa using h2

/-- `√Λ − Λ ⪰ 0` for `0 ⪯ Λ ⪯ I`. -/
lemma msqrt_sub_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hA1 : (1 - A).PosSemidef) :
    (msqrt A - A).PosSemidef := by
  have hsa : IsSelfAdjoint A := hA.isHermitian
  have hspec : ∀ x ∈ spectrum ℝ A, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    refine ⟨spec_nonneg hA x hx, ?_⟩
    have hmem : 1 - x ∈ spectrum ℝ (algebraMap ℝ (Matrix ι ι ℂ) 1 - A) := by
      rw [← spectrum.singleton_sub_eq]
      exact Set.sub_mem_sub rfl hx
    rw [map_one] at hmem
    linarith [spec_nonneg hA1 _ hmem]
  have heq : msqrt A - A = cfc (fun x : ℝ => Real.sqrt x - x) A := by
    rw [cfc_sub (fun x : ℝ => Real.sqrt x) (fun x : ℝ => x) A, cfc_id' ℝ A hsa]
    rfl
  rw [heq]
  have hH : (cfc (fun x : ℝ => Real.sqrt x - x) A).IsHermitian :=
    cfc_predicate (fun x : ℝ => Real.sqrt x - x) A
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hi := hH.eigenvalues_mem_spectrum_real i
  rw [cfc_map_spectrum (fun x : ℝ => Real.sqrt x - x) A hsa] at hi
  obtain ⟨x, hx, hxe⟩ := hi
  show 0 ≤ hH.eigenvalues i
  rw [← hxe]
  show 0 ≤ Real.sqrt x - x
  obtain ⟨h0, h1⟩ := hspec x hx
  have hs1 : Real.sqrt x ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  nlinarith [Real.sqrt_nonneg x]

lemma trace_herm_im {A B : Matrix ι ι ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) : (A * B).trace.im = 0 := by
  have h : star ((A * B).trace) = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hB, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  simp at this
  linarith

end L1Aux

open L1Aux in
/-- arXiv:2610.03674v1, Lemma 1 (coherent gentle measurement), p. 4.
Let `{p_j, ϕ_B(j)}` be an ensemble with purifications `|ϕ(j)⟩_BE` (`ϕ_B(j) = Tr_E |ϕ(j)⟩⟨ϕ(j)|`)
and `{Λ_B(j)}` a POVM with `∑_j p_j Tr[Λ_B(j) ϕ_B(j)] ≥ 1 − ϵ` (1). With the coherent
implementation `V : |ψ⟩_BE ↦ ∑_j √Λ_B(j) |ψ⟩_BE |j⟩_{A′}` (2), the states
`|Ψ⟩_{AA′BE} = ∑_j √p_j |j⟩_A V|ϕ(j)⟩_BE` (3) and `|Ψ′⟩_{AA′BE} = ∑_j √p_j |j⟩_A |ϕ(j)⟩_BE |j⟩_{A′}` (4)
satisfy `⟨Ψ′|Ψ⟩ ≥ 1 − ϵ`: the inner product is real and at least `1 − ϵ`. -/
theorem solution {J β E : Type} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]
    [Fintype E] [DecidableEq E] (p : J → ℝ) (hp : IsProbVec p) (ϕ : J → β × E → ℂ)
    (hϕ : ∀ j, IsUnitVec (ϕ j)) (Λ : J → Matrix β β ℂ) (hΛ : IsPOVM Λ) (eps : ℝ)
    (h1 : 1 - eps ≤
      ∑ j, p j * ((Λ j * ZeroCapacityChannels.ptraceRight (pureDens (ϕ j))).trace).re) :
    let Ψ : J × J × β × E → ℂ := fun x =>
      (Real.sqrt (p x.1) : ℂ) * ∑ b' : β, msqrt (Λ x.2.1) x.2.2.1 b' * ϕ x.1 (b', x.2.2.2)
    let Ψ' : J × J × β × E → ℂ := fun x =>
      if x.2.1 = x.1 then (Real.sqrt (p x.1) : ℂ) * ϕ x.1 x.2.2 else 0
    (braket Ψ' Ψ).im = 0 ∧ 1 - eps ≤ (braket Ψ' Ψ).re := by
  intro Ψ Ψ'
  set ρ : J → Matrix β β ℂ := fun j => ZeroCapacityChannels.ptraceRight (pureDens (ϕ j)) with hρ
  have hp0 := hp.1
  have key : braket Ψ' Ψ = ∑ j, ((p j : ℝ) : ℂ) * (msqrt (Λ j) * ρ j).trace := by
    simp only [braket, dotProduct, Pi.star_apply, Ψ, Ψ', Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [hj']) (fun h => absurd (Finset.mem_univ j) h)]
    simp only [if_true]
    have hsp : star ((Real.sqrt (p j) : ℂ)) * (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 j)]
    simp only [hρ, Matrix.trace, Matrix.diag, Matrix.mul_apply, ZeroCapacityChannels.ptraceRight,
      pureDens, vecMulVec_apply, Matrix.of_apply, Pi.star_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    calc ∑ e, star ((Real.sqrt (p j) : ℂ) * ϕ j (b, e)) *
          ((Real.sqrt (p j) : ℂ) * ∑ b', msqrt (Λ j) b b' * ϕ j (b', e))
        = ∑ e, ∑ b', (p j : ℂ) * (msqrt (Λ j) b b' * (ϕ j (b', e) * star (ϕ j (b, e)))) := by
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b' _
          rw [star_mul', ← hsp]
          ring
      _ = ∑ b', ∑ e, (p j : ℂ) * (msqrt (Λ j) b b' * (ϕ j (b', e) * star (ϕ j (b, e)))) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro b' _
          rw [Finset.mul_sum, Finset.mul_sum]
  -- positivity facts
  have hρpsd : ∀ j, (ρ j).PosSemidef := by
    intro j
    have h : ρ j = ∑ e : E, vecMulVec (fun b => ϕ j (b, e)) (star (fun b => ϕ j (b, e))) := by
      ext b b'
      simp [hρ, ZeroCapacityChannels.ptraceRight, pureDens, vecMulVec_apply, Matrix.sum_apply]
    rw [h]
    exact Matrix.posSemidef_sum _ (fun e _ => posSemidef_vecMulVec_self_star _)
  have hΛ1 : ∀ j, (1 - Λ j).PosSemidef := by
    intro j
    have h : 1 - Λ j = ∑ k ∈ Finset.univ.erase j, Λ k := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), hΛ.2]
    rw [h]
    exact Matrix.posSemidef_sum _ (fun k _ => hΛ.1 k)
  have hge : ∀ j, ((Λ j * ρ j).trace).re ≤ ((msqrt (Λ j) * ρ j).trace).re := by
    intro j
    have h := trace_mul_psd_nonneg (msqrt_sub_psd (hΛ.1 j) (hΛ1 j)) (hρpsd j)
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
    linarith
  have him : ∀ j, ((msqrt (Λ j) * ρ j).trace).im = 0 := fun j =>
    trace_herm_im (msqrt_ct _) (hρpsd j).isHermitian
  rw [key]
  constructor
  · rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him j]
    ring
  · rw [Complex.re_sum]
    calc 1 - eps ≤ ∑ j, p j * ((Λ j * ρ j).trace).re := h1
      _ ≤ ∑ j, p j * ((msqrt (Λ j) * ρ j).trace).re := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hge j) (hp0 j)
      _ = ∑ j, (((p j : ℝ) : ℂ) * (msqrt (Λ j) * ρ j).trace).re := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
