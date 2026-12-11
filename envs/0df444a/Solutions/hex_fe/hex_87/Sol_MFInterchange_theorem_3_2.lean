-- Prove2me | solution 1 for MFInterchange.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:56:04.81923+00:00
-- url     : https://prove2.me/submissions/9175eb74-650b-4372-996f-fee021a14aa8

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_89.hex_1e.Thm_MFInterchange_lemma_F_1
import Theorems.hex_4b.hex_ab.Thm_MFInterchange_proposition_F_3
import Theorems.hex_3b.hex_c0.Thm_MFInterchange_lemma_G_2
import Theorems.hex_1d.hex_d9.Thm_MFInterchange_proposition_G_5

open Matrix MFInterchange
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace InterchangePort

private theorem thermal_exp_pos {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • H)).PosDef := by
  have h := hH.smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

private theorem kms_norm_data {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (β : ℝ) {X : Matrix ι ι ℂ} (hne : X ≠ 0) :
    SysBathGibbs.kmsInner β H X X = ((SysBathGibbs.kmsNorm β H X)^2 : ℝ) ∧
    0 < (SysBathGibbs.kmsNorm β H X)^2 := by
  let Z := (NormedSpace.exp ((-(β : ℂ)) • H)).trace.re
  have hz : 0 < Z := (Complex.pos_iff.mp (thermal_exp_pos hH β).trace_pos).1
  let Q := SysBathGibbs.gibbsPow β H (1/4)
  have hq : Q.PosDef := (thermal_exp_pos hH ((1/4)*β)).smul
    (Complex.pos_iff.mpr ⟨Real.rpow_pos_of_pos hz _,by simp⟩)
  have hh : Q * Q = SysBathGibbs.gibbsPow β H (1/2) := by
    let t : ℂ := -(((1/4 : ℝ)*β : ℝ) : ℂ)
    have e : t+t = -(((1/2 : ℝ)*β : ℝ):ℂ) := by dsimp [t]; push_cast; ring
    change ((↑(Z ^ (-(1/4):ℝ)) : ℂ) • NormedSpace.exp (t • H)) *
      ((↑(Z ^ (-(1/4):ℝ)) : ℂ) • NormedSpace.exp (t • H)) = _
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Complex.ofReal_mul,← Real.rpow_add hz,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,e]
    norm_num [SysBathGibbs.gibbsPow,Z]
  let M := Q*X*Q
  have pair : SysBathGibbs.kmsInner β H X X = (Mᴴ*M).trace := by
    unfold SysBathGibbs.kmsInner
    rw [← hh]
    simp only [M,conjTranspose_mul,hq.isHermitian.eq,mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  have nn := (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg)
  have sq : SysBathGibbs.kmsNorm β H X ^ 2 = (Mᴴ*M).trace.re := Real.sq_sqrt nn.1
  have mn : M ≠ 0 := by
    intro e
    apply hne
    apply hq.isUnit.mul_left_cancel
    apply hq.isUnit.mul_right_cancel
    simpa [M] using e
  refine ⟨?_, ?_⟩
  · rw [sq,pair]
    exact Complex.ext rfl (by simpa using nn.2.symm)
  · rw [sq]
    apply lt_of_le_of_ne nn.1
    intro e
    exact mn (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext e.symm nn.2.symm))

/-- A coercive estimate gives the spectral infimum bound directly, including when
there is no eigenvalue on the specified sector. -/
theorem spectral_of_kms_bound {d n : ℕ} (hd : 0 < d) (β : ℝ) (G : GellMann d)
    (S : Submodule ℂ (Op d n)) (c : ℝ)
    (h : ∀ X ∈ S, c * kmsN β X ^ 2 ≤ (kms β X (-(Lloc G β n X))).re) :
    (c : EReal) ≤ DaviesMFHeis.minSpecOn (Lloc G β n) S := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  apply le_sInf
  rintro _ ⟨μ,⟨X,hx,hn,he⟩,rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  obtain ⟨hp,hs⟩ := kms_norm_data (Ham_isHermitian d n) β hn
  have hh := h X hx
  rw [he,← neg_smul] at hh
  have ev : kms β X ((-μ) • X) = (-μ) * kms β X X := by
    simp [kms,SysBathGibbs.kmsInner]
  rw [ev] at hh
  change kms β X X = ((kmsN β X)^2 : ℝ) at hp
  rw [hp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re] at hh
  exact le_of_mul_le_mul_right hh hs

theorem local_coercive (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (G : GellMann d) (β : ℝ), 0 < β → ∀ n : ℕ, 2 ≤ n →
      ((∀ O ∈ Kd d n β, (1 / (n : ℝ)) * kmsN β O ^ 2 ≤ (kms β O (-(Lloc G β n O))).re) ∧
        (((1 / (n : ℝ) : ℝ) : EReal) ≤ DaviesMFHeis.minSpecOn (Lloc G β n) (Kd d n β))) ∧
      ((∀ O ∈ SnPerp d n β, 1 / (C₁ * Real.exp (C₂ * β)) * kmsN β O ^ 2 ≤
          (kms β O (-(Lloc G β n O))).re) ∧
        (((1 / (C₁ * Real.exp (C₂ * β)) : ℝ) : EReal) ≤
          DaviesMFHeis.minSpecOn (Lloc G β n) (SnPerp d n β))) := by
  obtain ⟨u,v,hu,hv,compare⟩ := proposition_G_5 d hd
  refine ⟨u,v,hu,hv,?_⟩
  intro G β hβ n hn
  have rotation := (lemma_F_1 d n hd hn G β hβ).2.1
  have compare_local :=  (proposition_F_3 d n hd hn G β hβ).2
  have perm := (lemma_G_2 d n hd hn β hβ).2.2
  have first (X) (hx : X ∈ Kd d n β) := (mul_le_mul_of_nonneg_left (rotation X hx.2)
    (show 0 ≤ 1/(n:ℝ) by positivity)).trans (compare_local X)
  have second (X) (hx : X ∈ SnPerp d n β) :
      1 / (u*Real.exp (v*β)) * kmsN β X^2 ≤ (kms β X (-(Lloc G β n X))).re := by
    have e := (perm X hx).trans (compare G n hn β hβ X)
    have pos : 0 < u*Real.exp (v*β) := mul_pos hu (Real.exp_pos _)
    rw [one_div,← div_eq_inv_mul]
    apply (div_le_iff₀ pos).mpr
    rw [mul_comm]
    exact (show kmsN β X ^ 2 ≤ 2*kmsN β X ^ 2 by nlinarith [sq_nonneg (kmsN β X)]).trans e
  exact ⟨⟨first,spectral_of_kms_bound (by omega) β G _ _ first⟩,
    ⟨second,spectral_of_kms_bound (by omega) β G _ _ second⟩⟩

end InterchangePort

open MFInterchange
theorem solution (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (G : GellMann d) (β : ℝ), 0 < β → ∀ n : ℕ, 2 ≤ n →
      ((∀ O ∈ Kd d n β, (1 / (n : ℝ)) * kmsN β O ^ 2 ≤ (kms β O (-(Lloc G β n O))).re) ∧
        (((1 / (n : ℝ) : ℝ) : EReal) ≤ DaviesMFHeis.minSpecOn (Lloc G β n) (Kd d n β))) ∧
      ((∀ O ∈ SnPerp d n β, 1 / (C₁ * Real.exp (C₂ * β)) * kmsN β O ^ 2 ≤
          (kms β O (-(Lloc G β n O))).re) ∧
        (((1 / (C₁ * Real.exp (C₂ * β)) : ℝ) : EReal) ≤
          DaviesMFHeis.minSpecOn (Lloc G β n) (SnPerp d n β))) := InterchangePort.local_coercive d hd
