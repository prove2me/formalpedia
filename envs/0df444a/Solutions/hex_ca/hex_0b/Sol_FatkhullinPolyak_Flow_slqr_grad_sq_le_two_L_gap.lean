-- Prove2me | solution 1 for FatkhullinPolyak.Flow.slqr_grad_sq_le_two_L_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:42:57.986997+00:00
-- url     : https://prove2.me/submissions/7497b36b-5890-4384-abe1-66ac6334ff2b

import Mathlib
import Definitions.hex_f0.hex_7d.Def_FatkhullinPolyak_Flow_LQR
import Definitions.hex_d9.hex_13.Def_FatkhullinPolyak_Discrete_LQR
import Theorems.hex_81.hex_ee.Thm_FatkhullinPolyak_Discrete_gradient_method_slqr_linear_rate

open Matrix

namespace DescBridge

variable {n m r : ℕ}

theorem lyapX_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin r) ℝ) :
    FatkhullinPolyak.Flow.lyapX A B C Q R K = FatkhullinPolyak.Discrete.lyapX A B C Q R K := by
  unfold FatkhullinPolyak.Flow.lyapX FatkhullinPolyak.Discrete.lyapX FatkhullinPolyak.Discrete.lyapSol
  have hiff : (∃! X : Matrix (Fin n) (Fin n) ℝ,
      (FatkhullinPolyak.Flow.closedLoop A B C K)ᵀ * X + X * FatkhullinPolyak.Flow.closedLoop A B C K +
        Cᵀ * Kᵀ * R * K * C + Q = 0) ↔
      (∃! X : Matrix (Fin n) (Fin n) ℝ, (A - B * K * C).transpose * X + X * (A - B * K * C) +
        (C.transpose * K.transpose * R * K * C + Q) = 0) := by
    simp only [FatkhullinPolyak.Flow.closedLoop, add_assoc]
  by_cases h : ∃! X : Matrix (Fin n) (Fin n) ℝ, (A - B * K * C).transpose * X + X * (A - B * K * C) +
        (C.transpose * K.transpose * R * K * C + Q) = 0
  · have h' := hiff.mpr h
    rw [dif_pos h', dif_pos h]
    have e1 := h'.exists.choose_spec
    have e2 := h.choose_spec.1
    apply h.unique
    · simpa only [FatkhullinPolyak.Flow.closedLoop, add_assoc] using e1
    · exact e2
  · have h' : ¬ _ := fun hh => h (hiff.mp hh)
    rw [dif_neg h', dif_neg h]

theorem lyapY_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin r) ℝ) :
    FatkhullinPolyak.Flow.lyapY A B C Sig K = FatkhullinPolyak.Discrete.lyapY A B C Sig K := by
  unfold FatkhullinPolyak.Flow.lyapY FatkhullinPolyak.Discrete.lyapY FatkhullinPolyak.Discrete.lyapSol
  have hiff : (∃! Y : Matrix (Fin n) (Fin n) ℝ,
      FatkhullinPolyak.Flow.closedLoop A B C K * Y + Y * (FatkhullinPolyak.Flow.closedLoop A B C K)ᵀ
        + Sig = 0) ↔
      (∃! X : Matrix (Fin n) (Fin n) ℝ, (A - B * K * C).transpose.transpose * X +
        X * (A - B * K * C).transpose + Sig = 0) := by
    simp only [FatkhullinPolyak.Flow.closedLoop, Matrix.transpose_transpose]
  by_cases h : ∃! X : Matrix (Fin n) (Fin n) ℝ, (A - B * K * C).transpose.transpose * X +
        X * (A - B * K * C).transpose + Sig = 0
  · have h' := hiff.mpr h
    rw [dif_pos h', dif_pos h]
    have e1 := h'.exists.choose_spec
    have e2 := h.choose_spec.1
    apply h.unique
    · simpa only [FatkhullinPolyak.Flow.closedLoop, Matrix.transpose_transpose] using e1
    · exact e2
  · have h' : ¬ _ := fun hh => h (hiff.mp hh)
    rw [dif_neg h', dif_neg h]

theorem cost_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sig : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin r) ℝ) :
    FatkhullinPolyak.Flow.cost A B C Q R Sig K = FatkhullinPolyak.Discrete.lqrCost A B C Q R Sig K := by
  unfold FatkhullinPolyak.Flow.cost FatkhullinPolyak.Discrete.lqrCost
  rw [lyapX_eq]

theorem grad_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sig : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin r) ℝ) :
    FatkhullinPolyak.Flow.grad A B C Q R Sig K = FatkhullinPolyak.Discrete.lqrGrad A B C Q R Sig K := by
  unfold FatkhullinPolyak.Flow.grad FatkhullinPolyak.Discrete.lqrGrad
  rw [lyapX_eq, lyapY_eq]

theorem stab_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) :
    FatkhullinPolyak.Flow.stabSet A B C = FatkhullinPolyak.Discrete.stabSet A B C := rfl

theorem sublevel_eq (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Sig : Matrix (Fin n) (Fin n) ℝ) (K₀ : Matrix (Fin m) (Fin r) ℝ) :
    FatkhullinPolyak.Flow.sublevel A B C Q R Sig K₀ =
      FatkhullinPolyak.Discrete.sublevel A B C Q R Sig K₀ := by
  ext K
  simp only [FatkhullinPolyak.Flow.sublevel, FatkhullinPolyak.Discrete.sublevel, Set.mem_ofPred_eq,
    cost_eq, stab_eq]

theorem frob_eq {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    FatkhullinPolyak.Flow.frobNorm M = FatkhullinPolyak.Discrete.frobNorm M := rfl

end DescBridge

open FatkhullinPolyak.Flow in
theorem solution {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C = 1)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (Sig : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hSig : Sig.PosDef) (hB : B ≠ 0)
    (K₀ : Matrix (Fin m) (Fin n) ℝ) (hK₀ : K₀ ∈ stabSet A B C)
    (Kstar : Matrix (Fin m) (Fin n) ℝ) (hKstar : Kstar ∈ stabSet A B C)
    (hopt : ∀ K ∈ stabSet A B C, cost A B C Q R Sig Kstar ≤ cost A B C Q R Sig K)
    (L : ℝ) (hL : 0 < L)
    (hLip : ∀ K ∈ sublevel A B C Q R Sig K₀, ∀ K' ∈ sublevel A B C Q R Sig K₀,
      frobNorm (grad A B C Q R Sig K - grad A B C Q R Sig K') ≤ L * frobNorm (K - K')) :
    ∀ K ∈ sublevel A B C Q R Sig K₀,
      frobNorm (grad A B C Q R Sig K) ^ 2 ≤
        2 * L * (cost A B C Q R Sig K - cost A B C Q R Sig Kstar) := by
  subst hC
  intro K hK
  -- sublevel set of K is contained in that of K₀
  have hsub : ∀ K' ∈ sublevel A B 1 Q R Sig K, K' ∈ sublevel A B 1 Q R Sig K₀ :=
    fun K' hK' => ⟨hK'.1, hK'.2.trans hK.2⟩
  have hLipD : ∀ K₁ ∈ FatkhullinPolyak.Discrete.sublevel A B (1 : Matrix (Fin n) (Fin n) ℝ) Q R Sig K,
      ∀ K₂ ∈ FatkhullinPolyak.Discrete.sublevel A B (1 : Matrix (Fin n) (Fin n) ℝ) Q R Sig K,
      FatkhullinPolyak.Discrete.frobNorm
          (FatkhullinPolyak.Discrete.lqrGrad A B (1 : Matrix (Fin n) (Fin n) ℝ) Q R Sig K₁ -
            FatkhullinPolyak.Discrete.lqrGrad A B (1 : Matrix (Fin n) (Fin n) ℝ) Q R Sig K₂)
        ≤ L * FatkhullinPolyak.Discrete.frobNorm (K₁ - K₂) := by
    intro K₁ h₁ K₂ h₂
    rw [← DescBridge.sublevel_eq] at h₁ h₂
    have := hLip K₁ (hsub K₁ h₁) K₂ (hsub K₂ h₂)
    simpa only [DescBridge.grad_eq, DescBridge.frob_eq] using this
  have hoptD : ∀ K' ∈ FatkhullinPolyak.Discrete.stabSet A B (1 : Matrix (Fin n) (Fin n) ℝ),
      FatkhullinPolyak.Discrete.lqrCost A B (1 : Matrix (Fin n) (Fin n) ℝ) Q R Sig Kstar ≤
        FatkhullinPolyak.Discrete.lqrCost A B (1 : Matrix (Fin n) (Fin n) ℝ) Q R Sig K' := by
    intro K' hK'
    have := hopt K' hK'
    simpa only [DescBridge.cost_eq] using this
  have hmain := (FatkhullinPolyak.Discrete.gradient_method_slqr_linear_rate A B Q R Sig hQ hR hSig hB
    K hK.1 Kstar hKstar hoptD L hL hLipD (fun _ => 1 / L)).1
    (fun _ => ⟨by positivity, by rw [div_le_div_iff_of_pos_right hL]; norm_num⟩)
  obtain ⟨hin, hdec⟩ := hmain
  have h1 := hin 1
  have h2 := hdec 0
  simp only [FatkhullinPolyak.Discrete.gradIter] at h1 h2
  set K1 := K - (1 / L) • FatkhullinPolyak.Discrete.lqrGrad A B 1 Q R Sig K with hK1
  have hK1S : K1 ∈ stabSet A B 1 := h1.1
  have hge := hoptD K1 hK1S
  rw [DescBridge.cost_eq, DescBridge.cost_eq, DescBridge.grad_eq, DescBridge.frob_eq]
  have hcoef : 1 / L * (1 - L * (1 / L) / 2) = 1 / (2 * L) := by field_simp; ring
  rw [hcoef] at h2
  set g := FatkhullinPolyak.Discrete.frobNorm (FatkhullinPolyak.Discrete.lqrGrad A B 1 Q R Sig K) ^ 2
  have : g / (2 * L) ≤ FatkhullinPolyak.Discrete.lqrCost A B 1 Q R Sig K -
      FatkhullinPolyak.Discrete.lqrCost A B 1 Q R Sig Kstar := by
    have := h2; rw [one_div_mul_eq_div] at this; linarith
  rw [div_le_iff₀ (by positivity)] at this
  linarith
