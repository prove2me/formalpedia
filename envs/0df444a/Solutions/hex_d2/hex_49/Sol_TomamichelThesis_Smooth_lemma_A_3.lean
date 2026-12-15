-- Prove2me | solution 1 for TomamichelThesis.Smooth.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:04:12.881078+00:00
-- url     : https://prove2.me/submissions/01940cf2-ae99-4bda-9964-e6845a34cc41

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_a8.hex_ee.Def_TomamichelThesis_Smooth_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace A3Aux

lemma psd_le_trace {n : Type} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) : (ρ.trace.re • (1 : Matrix n n ℂ) - ρ).PosSemidef := by
  have hH := hρ.1
  obtain ⟨t, ht⟩ : ∃ t, t = ρ.trace.re := ⟨_, rfl⟩
  have hsum : ∀ i, hH.eigenvalues i ≤ t := by
    intro i
    rw [ht, hH.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.single_le_sum (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)
  rw [← ht]
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U * star U = 1 := by
    simp [U]
  have key : t • (1 : Matrix n n ℂ) - ρ =
      U * diagonal (fun i => ((t - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    conv_lhs => rw [h1]
    have : diagonal (fun i => ((t - hH.eigenvalues i : ℝ) : ℂ)) =
        t • (1 : Matrix n n ℂ) - diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Complex.ext_iff]
      · simp [hij, diagonal_apply_ne _ hij]
    rw [this, mul_sub, sub_mul, ← star_eq_conjTranspose]
    congr 1
    rw [mul_smul_comm, mul_one, smul_mul_assoc, hU]
  rw [key]
  apply PosSemidef.mul_mul_conjTranspose_same
  apply PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply]
  exact_mod_cast sub_nonneg.mpr (hsum i)


variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

def HS (ρ : Matrix (a × b) (a × b) ℂ) : Set ℝ :=
  {lam : ℝ | ∃ σ : Matrix b b ℂ, TomamichelThesis.MinMax.IsSubnormalized σ ∧
    (((2 : ℝ) ^ (-lam) : ℝ) • ((1 : Matrix a a ℂ) ⊗ₖ σ) - ρ).PosSemidef}

lemma Hmin_eq (ρ : Matrix (a × b) (a × b) ℂ) :
    TomamichelThesis.MinMax.Hmin ρ = sSup (HS ρ) := rfl

lemma HS_nonempty [Nonempty b] (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) :
    (HS ρ).Nonempty := by
  set N : ℝ := (Fintype.card b : ℝ)
  have hN : 0 < N := by simp [N, Fintype.card_pos]
  set t := ρ.trace.re
  have ht : 0 ≤ t := by
    have := hρ.trace_nonneg
    exact (Complex.nonneg_iff.mp this).1
  set c : ℝ := (t + 1) * N
  have hc : 0 < c := by positivity
  refine ⟨-Real.logb 2 c, ((1 / N : ℝ) • (1 : Matrix b b ℂ)), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact PosSemidef.one.smul (by positivity)
  · simp [trace_smul, N]
  · simp [trace_smul, N]
  · rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hc, kronecker_smul, one_kronecker_one,
      smul_smul]
    have : c * (1 / N) = t + 1 := by simp [c]; field_simp
    rw [this, add_smul, one_smul, add_sub_right_comm]
    exact (psd_le_trace ρ hρ).add PosSemidef.one

lemma HS_bdd (ρ : Matrix (a × b) (a × b) ℂ) (hρ : 0 < ρ.trace.re) : BddAbove (HS ρ) := by
  refine ⟨-Real.logb 2 (ρ.trace.re / (Fintype.card a : ℝ)), ?_⟩
  rintro lam ⟨σ, ⟨hσ, hσ0, hσ1⟩, h⟩
  have h1 := (Complex.nonneg_iff.mp h.trace_nonneg).1
  rw [trace_sub, trace_smul, trace_kronecker, trace_one] at h1
  simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_zero] at h1
  set c : ℝ := (2 : ℝ) ^ (-lam)
  have hc : 0 < c := by positivity
  set A : ℝ := (Fintype.card a : ℝ)
  have hA0 : 0 ≤ A := by positivity
  have key : ρ.trace.re ≤ c * A := by
    calc ρ.trace.re ≤ c * (A * σ.trace.re) := by linarith
      _ ≤ c * (A * 1) := by gcongr
      _ = c * A := by ring
  have hApos : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · rw [← h] at key; simp at key; linarith
  have : ρ.trace.re / A ≤ c := by rw [div_le_iff₀ hApos]; linarith
  have h2 : Real.logb 2 (ρ.trace.re / A) ≤ Real.logb 2 c :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) this
  rw [show Real.logb 2 c = -lam by simp [c, Real.logb_rpow]] at h2
  linarith


section Coh
variable {x : Type} [Fintype x] [DecidableEq x]

open TomamichelThesis.Smooth

lemma P_herm : (coherentProj x a b)ᴴ = coherentProj x a b := by
  unfold coherentProj
  rw [diagonal_conjTranspose]
  congr 1; ext p; split_ifs <;> simp_all

lemma P_idem : coherentProj x a b * coherentProj x a b = coherentProj x a b := by
  unfold coherentProj
  rw [diagonal_mul_diagonal]
  congr 1; ext p; split_ifs <;> simp_all

def pinch (σ : Matrix (x × b) (x × b) ℂ) : Matrix (x × b) (x × b) ℂ :=
  ∑ y : x, diagonal (fun i : x × b => if i.1 = y then (1 : ℂ) else 0) * σ *
    diagonal (fun i : x × b => if i.1 = y then (1 : ℂ) else 0)

lemma pinch_apply (σ : Matrix (x × b) (x × b) ℂ) (i j : x × b) :
    pinch σ i j = if i.1 = j.1 then σ i j else 0 := by
  simp only [pinch, Matrix.sum_apply, diagonal_mul, mul_diagonal]
  by_cases h : i.1 = j.1
  · simp [h, ite_mul, mul_ite]
  · simp only [h, if_false, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with h1 h2 <;> first | rfl | (exfalso; exact h (h2.trans h1.symm))

lemma pinch_psd (σ : Matrix (x × b) (x × b) ℂ) (hσ : σ.PosSemidef) : (pinch σ).PosSemidef := by
  unfold pinch
  apply posSemidef_sum
  intro y _
  have := hσ.mul_mul_conjTranspose_same (diagonal (fun i : x × b => if i.1 = y then (1 : ℂ) else 0))
  convert this using 2
  rw [diagonal_conjTranspose]
  congr 1; ext p; split_ifs <;> simp_all

lemma pinch_trace (σ : Matrix (x × b) (x × b) ℂ) : (pinch σ).trace = σ.trace := by
  simp [trace, pinch_apply]

lemma part1 (τ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ) :
    HS τ ⊆ HS (coherentProj x a b * τ * coherentProj x a b) := by
  rintro lam ⟨σ, ⟨hσ, hσ0, hσ1⟩, h⟩
  refine ⟨pinch σ, ⟨pinch_psd σ hσ, by rw [pinch_trace]; exact hσ0,
    by rw [pinch_trace]; exact hσ1⟩, ?_⟩
  set c : ℝ := (2 : ℝ) ^ (-lam)
  have hc : 0 ≤ c := by positivity
  set Q : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ :=
    diagonal fun p => if p.1.1 = p.2.1 then 0 else 1
  have hQ : Qᴴ = Q := by
    simp only [Q]; rw [diagonal_conjTranspose]; congr 1; ext p; split_ifs <;> simp_all
  have key : c • ((1 : Matrix (x × a) (x × a) ℂ) ⊗ₖ pinch σ) -
      coherentProj x a b * τ * coherentProj x a b =
      coherentProj x a b * (c • ((1 : Matrix (x × a) (x × a) ℂ) ⊗ₖ σ) - τ) *
        (coherentProj x a b)ᴴ +
      c • (Q * ((1 : Matrix (x × a) (x × a) ℂ) ⊗ₖ pinch σ) * Qᴴ) := by
    rw [P_herm, hQ]
    ext i j
    simp only [coherentProj, Q, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal,
      kronecker_apply, pinch_apply, one_apply]
    obtain ⟨⟨x1, a1⟩, ⟨y1, b1⟩⟩ := i
    obtain ⟨⟨x2, a2⟩, ⟨y2, b2⟩⟩ := j
    simp only
    by_cases e1 : x1 = y1 <;> by_cases e2 : x2 = y2 <;> by_cases e3 : x1 = x2 <;>
      by_cases e4 : a1 = a2 <;> by_cases e5 : y1 = y2 <;>
      simp_all [pinch_apply]
  rw [key]
  apply PosSemidef.add (h.mul_mul_conjTranspose_same _)
  exact ((PosSemidef.one.kronecker (pinch_psd σ hσ)).mul_mul_conjTranspose_same Q).smul hc


def liftX (σ : Matrix (x × b) (x × b) ℂ) : Matrix (x × (x × b)) (x × (x × b)) ℂ :=
  diagonal (fun i : x × (x × b) => if i.1 = i.2.1 then (1 : ℂ) else 0) *
    ((1 : Matrix x x ℂ) ⊗ₖ σ) *
    diagonal (fun i : x × (x × b) => if i.1 = i.2.1 then (1 : ℂ) else 0)

lemma liftX_psd (σ : Matrix (x × b) (x × b) ℂ) (hσ : σ.PosSemidef) : (liftX σ).PosSemidef := by
  unfold liftX
  have := (PosSemidef.one.kronecker hσ).mul_mul_conjTranspose_same
    (diagonal (fun i : x × (x × b) => if i.1 = i.2.1 then (1 : ℂ) else 0))
  have hD : (diagonal (fun i : x × (x × b) => if i.1 = i.2.1 then (1 : ℂ) else 0))ᴴ =
      diagonal (fun i : x × (x × b) => if i.1 = i.2.1 then (1 : ℂ) else 0) := by
    rw [diagonal_conjTranspose]
    congr 1; ext p; split_ifs <;> simp_all
  rw [hD] at this
  exact this

lemma liftX_trace (σ : Matrix (x × b) (x × b) ℂ) : (liftX σ).trace = σ.trace := by
  simp [liftX, trace, Fintype.sum_prod_type, diagonal_mul, mul_diagonal, kronecker_apply,
    one_apply]

lemma part2 (ρ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ)
    (hcc : coherentProj x a b * ρ * coherentProj x a b = ρ) :
    HS ρ ⊆ HS (moveX ρ) := by
  rintro lam ⟨σ, ⟨hσ, hσ0, hσ1⟩, h⟩
  refine ⟨liftX σ, ⟨liftX_psd σ hσ, by rw [liftX_trace]; exact hσ0,
    by rw [liftX_trace]; exact hσ1⟩, ?_⟩
  set c : ℝ := (2 : ℝ) ^ (-lam)
  have key : c • ((1 : Matrix a a ℂ) ⊗ₖ liftX σ) - moveX ρ =
      moveX (coherentProj x a b * (c • ((1 : Matrix (x × a) (x × a) ℂ) ⊗ₖ σ) - ρ) *
        (coherentProj x a b)ᴴ) := by
    conv_lhs => rw [← hcc]
    rw [P_herm]
    ext i j
    simp only [coherentProj, moveX, liftX, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul,
      mul_diagonal, kronecker_apply, one_apply, submatrix_apply]
    obtain ⟨a1, x1, y1, b1⟩ := i
    obtain ⟨a2, x2, y2, b2⟩ := j
    simp only
    by_cases e1 : x1 = y1 <;> by_cases e2 : x2 = y2 <;> by_cases e3 : x1 = x2 <;>
      by_cases e4 : a1 = a2 <;>
      simp_all
  rw [key]
  exact (h.mul_mul_conjTranspose_same _).submatrix _

end Coh

end A3Aux

open TomamichelThesis.Smooth

lemma trace_pos_of_psd_ne {n : Type} [Fintype n] {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (h : ρ ≠ 0) : 0 < ρ.trace.re := by
  have h1 := Complex.nonneg_iff.mp hρ.trace_nonneg
  rcases h1.1.lt_or_eq with h2 | h2
  · exact h2
  · exfalso; apply h
    rw [← hρ.trace_eq_zero_iff]
    exact Complex.ext h2.symm h1.2.symm

theorem solution {x a b : Type} [Fintype x] [Fintype a] [Fintype b]
    [DecidableEq x] [DecidableEq a] [DecidableEq b]
    (τ : Matrix ((x × a) × (x × b)) ((x × a) × (x × b)) ℂ) (hτ : TomamichelThesis.MinMax.IsSubnormalized τ)
    (hρ : coherentProj x a b * τ * coherentProj x a b ≠ 0) :
    TomamichelThesis.MinMax.Hmin τ ≤ TomamichelThesis.MinMax.Hmin (coherentProj x a b * τ * coherentProj x a b) ∧
      TomamichelThesis.MinMax.Hmin (coherentProj x a b * τ * coherentProj x a b) ≤
        TomamichelThesis.MinMax.Hmin (moveX (coherentProj x a b * τ * coherentProj x a b)) := by
  have hne : Nonempty (x × b) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have : τ.trace = 0 := by simp [trace]
    have := hτ.2.1
    simp_all
  set P := coherentProj x a b
  set ρ := P * τ * P with hρdef
  have hρpsd : ρ.PosSemidef := by
    have := hτ.1.mul_mul_conjTranspose_same P
    rwa [A3Aux.P_herm] at this
  have hρtr : 0 < ρ.trace.re := trace_pos_of_psd_ne hρpsd hρ
  have hcc : P * ρ * P = ρ := by
    have hPP : P * P = P := A3Aux.P_idem
    rw [hρdef, ← mul_assoc, ← mul_assoc, hPP, mul_assoc (P * τ) P P, hPP]
  have hmtr : (moveX ρ).trace = ρ.trace := by
    simp only [trace, diag, moveX, submatrix_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  constructor
  · rw [A3Aux.Hmin_eq, A3Aux.Hmin_eq]
    exact csSup_le_csSup (A3Aux.HS_bdd ρ hρtr) (A3Aux.HS_nonempty τ hτ.1) (A3Aux.part1 τ)
  · rw [A3Aux.Hmin_eq, A3Aux.Hmin_eq]
    exact csSup_le_csSup (A3Aux.HS_bdd _ (by rw [hmtr]; exact hρtr))
      (A3Aux.HS_nonempty ρ hρpsd) (A3Aux.part2 ρ hcc)
