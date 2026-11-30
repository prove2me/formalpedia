-- Prove2me | solution 1 for LeeYangGap.SpectralGap.connected_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:21:47.192889+00:00
-- url     : https://prove2.me/submissions/28f4628b-27ad-491d-a464-3a5bbd10ac7c

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
import Theorems.hex_0c.hex_eb.Thm_LeeYangGap_SpectralGap_gibbs_two_insertion_le
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace CDLip

lemma zProduct_norm_le {n : ℕ} (S : Finset (Fin n)) : ‖zProduct S‖ ≤ 1 := by
  unfold zProduct
  rw [Matrix.l2_opNorm_diagonal]
  refine pi_norm_le_iff_of_nonneg zero_le_one |>.2 fun x => ?_
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
  split_ifs <;> simp

/-- derivative of the Heisenberg-evolved operator -/
lemma hasDerivAt_W {ι : Type*} [Fintype ι] [DecidableEq ι] (H A : Matrix ι ι ℂ) (z : ℂ) :
    HasDerivAt (fun u : ℂ => NormedSpace.exp ((-u) • H) * A * NormedSpace.exp (u • H))
      (NormedSpace.exp ((-z) • H) * (A * H - H * A) * NormedSpace.exp (z • H)) z := by
  have h1 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • (-H)))
      (NormedSpace.exp (z • (-H)) * (-H)) z := hasDerivAt_exp_smul_const (-H) z
  have h2 : HasDerivAt (fun u : ℂ => NormedSpace.exp (u • H))
      (NormedSpace.exp (z • H) * H) z := hasDerivAt_exp_smul_const H z
  have h3 := (h1.mul_const A).mul h2
  have e1 : ∀ u : ℂ, u • (-H) = (-u) • H := fun u => by rw [smul_neg, neg_smul]
  simp only [e1] at h3
  have hc : Commute (NormedSpace.exp (z • H)) H :=
    ((Commute.refl H).smul_left z).exp_left
  have hc' : Commute (NormedSpace.exp ((-z) • H)) H :=
    ((Commute.refl H).smul_left (-z)).exp_left
  refine h3.congr_deriv ?_
  rw [hc.eq]
  noncomm_ring

end CDLip

open CDLip in
theorem solution {n : ℕ} (B : System n) (hLY : IsLeeYang B) (h : ℝ) (hh : 0 ≤ h)
    (β : ℝ) (hβ : 0 < β) (S : Finset (Fin n)) (t t' : ℝ) (ht : 0 ≤ t) (htβ : t ≤ β)
    (ht' : 0 ≤ t') (ht'β : t' ≤ β) :
    ‖connected B h β S t - connected B h β S t'‖ ≤ 2 * gamma B h * |t - t'| := by
  obtain ⟨hHerm, hrest⟩ := field_basic B h
  obtain ⟨_, hnormH⟩ := hrest hLY
  have hHn := hnormH hh
  set H := fieldHamiltonian B h with hHdef
  set Zs := zProduct S with hZs
  set Eb := mexp ((-β : ℂ) • H) with hEb
  set p := partition H β with hp
  set C := Zs * H - H * Zs with hC
  have hZ1 : ‖Zs‖ ≤ 1 := zProduct_norm_le S
  have hCn : ‖C‖ ≤ 2 * gamma B h := by
    calc ‖C‖ ≤ ‖Zs * H‖ + ‖H * Zs‖ := norm_sub_le _ _
      _ ≤ ‖Zs‖ * ‖H‖ + ‖H‖ * ‖Zs‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * gamma B h + gamma B h * 1 := by
          have := norm_nonneg H
          nlinarith [mul_le_mul hZ1 hHn (norm_nonneg _) zero_le_one,
            mul_le_mul hHn hZ1 (norm_nonneg _) (this.trans hHn)]
      _ = 2 * gamma B h := by ring
  -- φ(z)
  let φ : ℂ → ℂ := fun z =>
    Matrix.trace (Eb * Zs * (NormedSpace.exp ((-z) • H) * Zs * NormedSpace.exp (z • H)))
  let φ' : ℂ → ℂ := fun z =>
    Matrix.trace (Eb * Zs * (NormedSpace.exp ((-z) • H) * C * NormedSpace.exp (z • H)))
  have hφ : ∀ z : ℂ, HasDerivAt φ (φ' z) z := by
    intro z
    have hW := hasDerivAt_W H Zs z
    have hL := (hW.const_mul (Eb * Zs))
    let T : Matrix (Config n) (Config n) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Config n) ℂ ℂ)
    have := T.hasFDerivAt.comp_hasDerivAt z hL
    exact this
  have htp : ∀ s : ℝ, twoPoint H Zs Zs β s = p⁻¹ * φ s := by
    intro s
    simp only [twoPoint, gibbs, φ, mexp, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc,
      hEb, hp]
  -- derivative bound
  have hbound : ∀ s : ℝ, 0 ≤ s → s ≤ β → ‖φ' s‖ ≤ ‖Zs‖ * ‖C‖ * (Matrix.trace Eb).re := by
    intro s hs hsβ
    have key : φ' s = Matrix.trace (Zs * mexp ((-s : ℂ) • H) * C * mexp ((-(β - s) : ℂ) • H)) := by
      simp only [φ']
      have hexp : NormedSpace.exp ((s : ℂ) • H) * Eb = mexp ((-(β - s) : ℂ) • H) := by
        simp only [hEb, mexp]
        rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl H).smul_left _ |>.smul_right _)]
        congr 1; rw [← add_smul]; congr 1; ring
      rw [← hexp, Matrix.trace_mul_comm (Eb * Zs), ← mul_assoc, Matrix.trace_mul_comm _ Zs]
      simp only [mexp, mul_assoc]
    rw [key]
    exact gibbs_two_insertion_le H hHerm Zs C s β hs hsβ
  -- mean value on the real segment
  have hreal : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ β →
      ‖φ b - φ a‖ ≤ ‖Zs‖ * ‖C‖ * (Matrix.trace Eb).re * (b - a) := by
    intro a b ha hab hb
    have hd : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun y : ℝ => φ y) (φ' x) (Set.Icc a b) x :=
      fun x _ => ((hφ x).comp_ofReal).hasDerivWithinAt
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun y : ℝ => φ y) hd
      (fun x hx => hbound x (ha.trans hx.1) (hx.2.le.trans hb)) b ⟨hab, le_rfl⟩
    simpa using this
  have hdiff : ‖φ t - φ t'‖ ≤ ‖Zs‖ * ‖C‖ * (Matrix.trace Eb).re * |t - t'| := by
    rcases le_total t' t with h1 | h1
    · rw [abs_of_nonneg (by linarith)]; exact hreal t' t ht' h1 htβ
    · rw [norm_sub_rev, abs_of_nonpos (by linarith), neg_sub]; exact hreal t t' ht h1 ht'β
  have hconn : connected B h β S t - connected B h β S t' = p⁻¹ * (φ t - φ t') := by
    simp only [connected, ← hHdef, ← hZs, htp]; ring
  rw [hconn, norm_mul, norm_inv]
  have hpEb : p = Matrix.trace Eb := rfl
  by_cases hp0 : p = 0
  · rw [hp0]; simp; exact mul_nonneg (by linarith [norm_nonneg H]) (abs_nonneg _)
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have hre : (Matrix.trace Eb).re ≤ ‖p‖ := hpEb ▸ Complex.re_le_norm _
  calc ‖p‖⁻¹ * ‖φ t - φ t'‖ ≤ ‖p‖⁻¹ * (‖Zs‖ * ‖C‖ * (Matrix.trace Eb).re * |t - t'|) := by gcongr
    _ ≤ ‖p‖⁻¹ * (‖Zs‖ * ‖C‖ * ‖p‖ * |t - t'|) := by gcongr
    _ = ‖Zs‖ * ‖C‖ * |t - t'| := by field_simp
    _ ≤ 1 * (2 * gamma B h) * |t - t'| := by gcongr
    _ = 2 * gamma B h * |t - t'| := by ring
