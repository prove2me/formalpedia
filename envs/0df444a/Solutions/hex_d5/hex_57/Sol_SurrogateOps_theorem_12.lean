-- Prove2me | solution 1 for SurrogateOps.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:08:08.770998+00:00
-- url     : https://prove2.me/submissions/e6df73ad-202a-451d-afbf-377193ce79d1

import Mathlib
import Definitions.hex_54.hex_6d.Def_SurrogateOps_GradAccAt
import Definitions.hex_ff.hex_51.Def_SurrogateOps_HessAccAt

open SurrogateOps

/-- **Theorem 12 (Hessian accuracy at `x0`).** Chen, Hare, Jarry-Bolduc, Error Analysis of Surrogate Models Constructed through Operations on
Sub-models, arXiv:2112.08411v1, Theorem 12, pp.7–8.
For `F = f₁f₂`, `F̃_Δ = f̃_{1,Δ}f̃_{2,Δ}`, models exact at `x0` and
`N = min{N^g_1, N^g_2, N^h_1, N^h_2}`: `‖∇²F(x0) - ∇²F̃_Δ(x0)‖ ≤ K Δ^N` with `K` the constant of the
page, and `{F̃_Δ}` provides order-`N` Hessian accuracy of `F` at `x0`.

**Formalization Note.** Order-∞ function accuracy at `x0` with constant `0` is the equality
`fm Δ x0 = f x0` (p.6). `∇²f̃_Δ(x0)` must exist for the page's statement to make sense; `hm₁`, `hm₂`
state that (`ContDiffAt`: every `C²` model qualifies). `Mg₁`, `Mg₂` bound `‖∇f₁‖`, `‖∇f₂‖` on `B_Δ̄(x0)`
(p.4). `Mgt₁`, `Mgt₂` are the uniform bounds of `‖∇f̃_Δ(x0)‖` (Corollary 5). They are hypotheses rather
than `sSup`s, so the theorem holds for every valid choice. -/
theorem solution {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar Ng₁ Ng₂ Nh₁ Nh₂ κg₁ κg₂ κh₁ κh₂ Mg₁ Mg₂ Mgt₁ Mgt₂ NF K : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (hm₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiffAt ℝ 2 (fm₁ Δ) x0)
    (hm₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ContDiffAt ℝ 2 (fm₂ Δ) x0)
    (he₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₁ Δ x0 = f₁ x0)
    (he₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, fm₂ Δ x0 = f₂ x0)
    (hg₁ : GradAccAt f₁ fm₁ x0 Δbar Ng₁ κg₁)
    (hg₂ : GradAccAt f₂ fm₂ x0 Δbar Ng₂ κg₂)
    (hh₁ : HessAccAt f₁ fm₁ x0 Δbar Nh₁ κh₁)
    (hh₂ : HessAccAt f₂ fm₂ x0 Δbar Nh₂ κh₂)
    (hMg₁ : ∀ x ∈ Metric.closedBall x0 Δbar, ‖fderiv ℝ f₁ x‖ ≤ Mg₁)
    (hMg₂ : ∀ x ∈ Metric.closedBall x0 Δbar, ‖fderiv ℝ f₂ x‖ ≤ Mg₂)
    (hMgt₁ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fm₁ Δ) x0‖ ≤ Mgt₁)
    (hMgt₂ : ∀ Δ ∈ Set.Ioc 0 Δbar, ‖fderiv ℝ (fm₂ Δ) x0‖ ≤ Mgt₂)
    (hNF : NF = min (min Ng₁ Ng₂) (min Nh₁ Nh₂))
    (hK : K = (Mg₂ + Mgt₂) * κg₁ * Δbar ^ (Ng₁ - NF)
        + (Mg₁ + Mgt₁) * κg₂ * Δbar ^ (Ng₂ - NF)
        + |f₂ x0| * κh₁ * Δbar ^ (Nh₁ - NF)
        + |f₁ x0| * κh₂ * Δbar ^ (Nh₂ - NF)) :
    (∀ Δ ∈ Set.Ioc 0 Δbar,
      ‖fderiv ℝ (fderiv ℝ (fun x => f₁ x * f₂ x)) x0
          - fderiv ℝ (fderiv ℝ (fun x => fm₁ Δ x * fm₂ Δ x)) x0‖
        ≤ K * Δ ^ NF) ∧
    ∃ κ, HessAccAt (fun x => f₁ x * f₂ x) (fun Δ x => fm₁ Δ x * fm₂ Δ x) x0 Δbar NF κ := by
      have key : ∀ g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffAt ℝ 2 g₁ x0 → ContDiffAt ℝ 2 g₂ x0 →
          fderiv ℝ (fderiv ℝ (fun x => g₁ x * g₂ x)) x0
            = g₁ x0 • fderiv ℝ (fderiv ℝ g₂) x0 + (fderiv ℝ g₁ x0).smulRight (fderiv ℝ g₂ x0)
              + (g₂ x0 • fderiv ℝ (fderiv ℝ g₁) x0 + (fderiv ℝ g₂ x0).smulRight (fderiv ℝ g₁ x0)) := by
        intro g₁ g₂ h₁ h₂
        have ev₁ : ∀ᶠ y in nhds x0, ContDiffAt ℝ 2 g₁ y := h₁.eventually (by simp)
        have ev₂ : ∀ᶠ y in nhds x0, ContDiffAt ℝ 2 g₂ y := h₂.eventually (by simp)
        have heq : fderiv ℝ (fun x => g₁ x * g₂ x) =ᶠ[nhds x0]
            fun x => g₁ x • fderiv ℝ g₂ x + g₂ x • fderiv ℝ g₁ x := by
          filter_upwards [ev₁, ev₂] with y hy₁ hy₂
          exact fderiv_fun_mul (hy₁.differentiableAt (by norm_num)) (hy₂.differentiableAt (by norm_num))
        rw [heq.fderiv_eq]
        have d₁ : DifferentiableAt ℝ (fderiv ℝ g₁) x0 :=
          (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have d₂ : DifferentiableAt ℝ (fderiv ℝ g₂) x0 :=
          (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
        have c₁ : DifferentiableAt ℝ g₁ x0 := h₁.differentiableAt (by norm_num)
        have c₂ : DifferentiableAt ℝ g₂ x0 := h₂.differentiableAt (by norm_num)
        exact ((c₁.hasFDerivAt.smul d₂.hasFDerivAt).add (c₂.hasFDerivAt.smul d₁.hasFDerivAt)).fderiv

      obtain ⟨hNg₁, hκg₁, hG₁⟩ := hg₁
      obtain ⟨hNg₂, hκg₂, hG₂⟩ := hg₂
      obtain ⟨hNh₁, hκh₁, hH₁⟩ := hh₁
      obtain ⟨hNh₂, hκh₂, hH₂⟩ := hh₂
      have hx0 : x0 ∈ Metric.closedBall x0 Δbar := Metric.mem_closedBall_self hΔbar.le
      have hbar : Δbar ∈ Set.Ioc 0 Δbar := ⟨hΔbar, le_rfl⟩
      have hMg₁0 : 0 ≤ Mg₁ := (norm_nonneg _).trans (hMg₁ x0 hx0)
      have hMg₂0 : 0 ≤ Mg₂ := (norm_nonneg _).trans (hMg₂ x0 hx0)
      have hMgt₁0 : 0 ≤ Mgt₁ := (norm_nonneg _).trans (hMgt₁ Δbar hbar)
      have hMgt₂0 : 0 ≤ Mgt₂ := (norm_nonneg _).trans (hMgt₂ Δbar hbar)
      have hNF0 : 0 ≤ NF := by
        rw [hNF]; exact le_min (le_min hNg₁ hNg₂) (le_min hNh₁ hNh₂)
      have hNFle1 : NF ≤ Ng₁ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_left _ _)
      have hNFle2 : NF ≤ Ng₂ := by rw [hNF]; exact (min_le_left _ _).trans (min_le_right _ _)
      have hNFle3 : NF ≤ Nh₁ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_left _ _)
      have hNFle4 : NF ≤ Nh₂ := by rw [hNF]; exact (min_le_right _ _).trans (min_le_right _ _)
      have hK0 : 0 ≤ K := by
        rw [hK]
        have := Real.rpow_nonneg hΔbar.le (Ng₁ - NF)
        have := Real.rpow_nonneg hΔbar.le (Ng₂ - NF)
        have := Real.rpow_nonneg hΔbar.le (Nh₁ - NF)
        have := Real.rpow_nonneg hΔbar.le (Nh₂ - NF)
        have := abs_nonneg (f₁ x0)
        have := abs_nonneg (f₂ x0)
        positivity
      have pw : ∀ Δ ∈ Set.Ioc (0:ℝ) Δbar, ∀ N : ℝ, NF ≤ N → Δ ^ N ≤ Δbar ^ (N - NF) * Δ ^ NF := by
        intro Δ hΔ N hN
        have : Δ ^ N = Δ ^ (N - NF) * Δ ^ NF := by
          rw [← Real.rpow_add hΔ.1]; congr 1; ring
        rw [this]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hΔ.1.le _)
        exact Real.rpow_le_rpow hΔ.1.le hΔ.2 (by linarith)
      have main : ∀ Δ ∈ Set.Ioc 0 Δbar,
          ‖fderiv ℝ (fderiv ℝ (fun x => f₁ x * f₂ x)) x0
              - fderiv ℝ (fderiv ℝ (fun x => fm₁ Δ x * fm₂ Δ x)) x0‖ ≤ K * Δ ^ NF := by
        intro Δ hΔ
        rw [key f₁ f₂ (hf₁.contDiffAt) (hf₂.contDiffAt), key _ _ (hm₁ Δ hΔ) (hm₂ Δ hΔ),
          he₁ Δ hΔ, he₂ Δ hΔ]
        set a1 := fderiv ℝ f₁ x0
        set a2 := fderiv ℝ f₂ x0
        set b1 := fderiv ℝ (fm₁ Δ) x0
        set b2 := fderiv ℝ (fm₂ Δ) x0
        set H1 := fderiv ℝ (fderiv ℝ f₁) x0
        set H2 := fderiv ℝ (fderiv ℝ f₂) x0
        set G1 := fderiv ℝ (fderiv ℝ (fm₁ Δ)) x0
        set G2 := fderiv ℝ (fderiv ℝ (fm₂ Δ)) x0
        have expand : f₁ x0 • H2 + a1.smulRight a2 + (f₂ x0 • H1 + a2.smulRight a1)
            - (f₁ x0 • G2 + b1.smulRight b2 + (f₂ x0 • G1 + b2.smulRight b1))
            = f₁ x0 • (H2 - G2) + f₂ x0 • (H1 - G1) + (a1 - b1).smulRight a2
              + b1.smulRight (a2 - b2) + (a2 - b2).smulRight a1 + b2.smulRight (a1 - b1) := by
          ext x y
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
          ring
        rw [expand]
        have e1 := hG₁ Δ hΔ
        have e2 := hG₂ Δ hΔ
        have e3 := hH₁ Δ hΔ
        have e4 := hH₂ Δ hΔ
        have m1 := hMg₁ x0 hx0
        have m2 := hMg₂ x0 hx0
        have m3 := hMgt₁ Δ hΔ
        have m4 := hMgt₂ Δ hΔ
        have p1 := pw Δ hΔ Ng₁ hNFle1
        have p2 := pw Δ hΔ Ng₂ hNFle2
        have p3 := pw Δ hΔ Nh₁ hNFle3
        have p4 := pw Δ hΔ Nh₂ hNFle4
        have tri : ‖f₁ x0 • (H2 - G2) + f₂ x0 • (H1 - G1) + (a1 - b1).smulRight a2
              + b1.smulRight (a2 - b2) + (a2 - b2).smulRight a1 + b2.smulRight (a1 - b1)‖
            ≤ |f₁ x0| * ‖H2 - G2‖ + |f₂ x0| * ‖H1 - G1‖ + ‖a1 - b1‖ * ‖a2‖ + ‖b1‖ * ‖a2 - b2‖
              + ‖a2 - b2‖ * ‖a1‖ + ‖b2‖ * ‖a1 - b1‖ := by
          have t1 := norm_add_le (f₁ x0 • (H2 - G2)) (f₂ x0 • (H1 - G1))
          have t2 := norm_add_le (f₁ x0 • (H2 - G2) + f₂ x0 • (H1 - G1)) ((a1 - b1).smulRight a2)
          have t3 := norm_add_le (f₁ x0 • (H2 - G2) + f₂ x0 • (H1 - G1) + (a1 - b1).smulRight a2)
            (b1.smulRight (a2 - b2))
          have t4 := norm_add_le (f₁ x0 • (H2 - G2) + f₂ x0 • (H1 - G1) + (a1 - b1).smulRight a2
            + b1.smulRight (a2 - b2)) ((a2 - b2).smulRight a1)
          have t5 := norm_add_le (f₁ x0 • (H2 - G2) + f₂ x0 • (H1 - G1) + (a1 - b1).smulRight a2
            + b1.smulRight (a2 - b2) + (a2 - b2).smulRight a1) (b2.smulRight (a1 - b1))
          have u1 : ‖f₁ x0 • (H2 - G2)‖ ≤ |f₁ x0| * ‖H2 - G2‖ := by
            exact (ContinuousLinearMap.opNorm_smul_le (f₁ x0) (H2 - G2)).trans_eq (by rw [Real.norm_eq_abs])
          have u2 : ‖f₂ x0 • (H1 - G1)‖ ≤ |f₂ x0| * ‖H1 - G1‖ := by
            exact (ContinuousLinearMap.opNorm_smul_le (f₂ x0) (H1 - G1)).trans_eq (by rw [Real.norm_eq_abs])
          have u3 := ContinuousLinearMap.norm_smulRight_apply (a1 - b1) a2
          have u4 := ContinuousLinearMap.norm_smulRight_apply b1 (a2 - b2)
          have u5 := ContinuousLinearMap.norm_smulRight_apply (a2 - b2) a1
          have u6 := ContinuousLinearMap.norm_smulRight_apply b2 (a1 - b1)
          linarith
        refine tri.trans ?_
        have q1 : |f₁ x0| * ‖H2 - G2‖ ≤ |f₁ x0| * κh₂ * Δbar ^ (Nh₂ - NF) * Δ ^ NF := by
          calc |f₁ x0| * ‖H2 - G2‖ ≤ |f₁ x0| * (κh₂ * Δ ^ Nh₂) :=
                mul_le_mul_of_nonneg_left e4 (abs_nonneg _)
            _ ≤ |f₁ x0| * (κh₂ * (Δbar ^ (Nh₂ - NF) * Δ ^ NF)) := by gcongr
            _ = _ := by ring
        have q2 : |f₂ x0| * ‖H1 - G1‖ ≤ |f₂ x0| * κh₁ * Δbar ^ (Nh₁ - NF) * Δ ^ NF := by
          calc |f₂ x0| * ‖H1 - G1‖ ≤ |f₂ x0| * (κh₁ * Δ ^ Nh₁) :=
                mul_le_mul_of_nonneg_left e3 (abs_nonneg _)
            _ ≤ |f₂ x0| * (κh₁ * (Δbar ^ (Nh₁ - NF) * Δ ^ NF)) := by gcongr
            _ = _ := by ring
        have r1 : ‖a1 - b1‖ ≤ κg₁ * Δbar ^ (Ng₁ - NF) * Δ ^ NF := by
          calc ‖a1 - b1‖ ≤ κg₁ * Δ ^ Ng₁ := e1
            _ ≤ κg₁ * (Δbar ^ (Ng₁ - NF) * Δ ^ NF) := by gcongr
            _ = _ := by ring
        have r2 : ‖a2 - b2‖ ≤ κg₂ * Δbar ^ (Ng₂ - NF) * Δ ^ NF := by
          calc ‖a2 - b2‖ ≤ κg₂ * Δ ^ Ng₂ := e2
            _ ≤ κg₂ * (Δbar ^ (Ng₂ - NF) * Δ ^ NF) := by gcongr
            _ = _ := by ring
        have s1 : ‖a1 - b1‖ * ‖a2‖ ≤ (κg₁ * Δbar ^ (Ng₁ - NF) * Δ ^ NF) * Mg₂ :=
          mul_le_mul r1 m2 (norm_nonneg _) (by
            have := Real.rpow_nonneg hΔbar.le (Ng₁ - NF)
            have := Real.rpow_nonneg hΔ.1.le NF
            positivity)
        have s2 : ‖b1‖ * ‖a2 - b2‖ ≤ Mgt₁ * (κg₂ * Δbar ^ (Ng₂ - NF) * Δ ^ NF) :=
          mul_le_mul m3 r2 (norm_nonneg _) hMgt₁0
        have s3 : ‖a2 - b2‖ * ‖a1‖ ≤ (κg₂ * Δbar ^ (Ng₂ - NF) * Δ ^ NF) * Mg₁ :=
          mul_le_mul r2 m1 (norm_nonneg _) (by
            have := Real.rpow_nonneg hΔbar.le (Ng₂ - NF)
            have := Real.rpow_nonneg hΔ.1.le NF
            positivity)
        have s4 : ‖b2‖ * ‖a1 - b1‖ ≤ Mgt₂ * (κg₁ * Δbar ^ (Ng₁ - NF) * Δ ^ NF) :=
          mul_le_mul m4 r1 (norm_nonneg _) hMgt₂0
        rw [hK]
        calc _ ≤ |f₁ x0| * κh₂ * Δbar ^ (Nh₂ - NF) * Δ ^ NF + |f₂ x0| * κh₁ * Δbar ^ (Nh₁ - NF) * Δ ^ NF
              + (κg₁ * Δbar ^ (Ng₁ - NF) * Δ ^ NF) * Mg₂ + Mgt₁ * (κg₂ * Δbar ^ (Ng₂ - NF) * Δ ^ NF)
              + (κg₂ * Δbar ^ (Ng₂ - NF) * Δ ^ NF) * Mg₁ + Mgt₂ * (κg₁ * Δbar ^ (Ng₁ - NF) * Δ ^ NF) := by
              linarith
          _ = _ := by ring
      exact ⟨main, K, hNF0, hK0, main⟩
