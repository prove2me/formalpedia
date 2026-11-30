-- Prove2me | solution 1 for GevreyGibbsSep.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:54:07.462012+00:00
-- url     : https://prove2.me/submissions/3ceafd9d-f5a8-49c1-970e-22b9f5d8ac98

import Mathlib
import Definitions.hex_86.hex_5b.Def_GevreyGibbsSep_Torus
import Definitions.hex_73.hex_b6.Def_GevreyGibbsSep_toTorus
import Definitions.hex_d1.hex_cb.Def_GevreyGibbsSep_periodCube
import Definitions.hex_e8.hex_f2.Def_GevreyGibbsSep_partitionFn
import Definitions.hex_15.hex_cb.Def_GevreyGibbsSep_gibbs
import Definitions.hex_35.hex_c4.Def_GevreyGibbsSep_iterPartial
import Definitions.hex_29.hex_57.Def_GevreyGibbsSep_partialDeriv
import Definitions.hex_ed.hex_86.Def_GevreyGibbsSep_InDotGevrey
import Definitions.hex_57.hex_d8.Def_GevreyGibbsSep_IsPeriodicSmooth
import Definitions.hex_62.hex_d7.Def_GevreyGibbsSep_GibbsClass
import Definitions.hex_2d.hex_1c.Def_GevreyGibbsSep_IsBump
import Theorems.hex_a6.hex_15.Thm_GevreyGibbsSep_theorem_3
import Theorems.hex_e7.hex_f5.Thm_GevreyGibbsSep_gevrey_step
import Definitions.hex_f5.hex_ad.Def_GevreyGibbsSep_Ncl

open MeasureTheory
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace GevreyGibbsSep.T4

theorem cdn {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (n : ℕ) : ContDiff ℝ n f :=
  hf.of_le (by exact_mod_cast le_top)

theorem iteratedDeriv_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (a e : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => f (a * y + e)) x = a ^ n * iteratedDeriv n f (a * x + e) := by
  have h1 : iteratedDeriv n (fun z => f (z + e)) = fun z => iteratedDeriv n f (z + e) := by
    have := iteratedDerivWithin_comp_add_const (f := f) (s := Set.univ) (n := n) e
    simpa [iteratedDerivWithin_univ] using this
  have hg : ContDiff ℝ n (fun z => f (z + e)) :=
    (cdn hf n).comp (contDiff_id.add contDiff_const)
  have := iteratedDeriv_comp_const_mul hg a
  have h2 : (fun y => f (a * y + e)) = fun y => (fun z => f (z + e)) (a * y) := rfl
  rw [h2, this]
  simp only
  rw [h1]

/-- the one-dimensional bump on `[w, ℓ - w]` -/
noncomputable def bb (θ : ℝ → ℝ) (w ℓ : ℝ) (y : ℝ) : ℝ :=
  θ (w⁻¹ * y + (-1)) - θ (w⁻¹ * y + (2 - ℓ / w))

section
variable {θ : ℝ → ℝ} {A B : ℝ} {m : ℕ}
  (hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθ0 : ∀ x : ℝ, x ≤ 0 → θ x = 0)
  (hθ1 : ∀ x : ℝ, 1 ≤ x → θ x = 1) (hθm : ∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1)
  (hθd : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv n θ x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m))
  {w ℓ : ℝ} (hw : 0 < w) (hwℓ : 4 * w ≤ ℓ)
include hw hwℓ

theorem arg1 (y : ℝ) : w⁻¹ * y + (-1) = y / w - 1 := by rw [div_eq_inv_mul]; ring
theorem arg2 (y : ℝ) : w⁻¹ * y + (2 - ℓ / w) = (y - ℓ) / w + 2 := by
  rw [div_eq_inv_mul, div_eq_inv_mul]; ring

include hθ0 hθ1 in
theorem bb_left (y : ℝ) (hy : y ≤ w) : bb θ w ℓ y = 0 := by
  unfold bb
  rw [arg1 hw hwℓ, arg2 hw hwℓ, hθ0, hθ0]
  · simp
  · have : (y - ℓ) / w ≤ -3 := by rw [div_le_iff₀ hw]; linarith
    linarith
  · have : y / w ≤ 1 := by rw [div_le_iff₀ hw]; linarith
    linarith

include hθ0 hθ1 in
theorem bb_right (y : ℝ) (hy : ℓ - w ≤ y) : bb θ w ℓ y = 0 := by
  unfold bb
  rw [arg1 hw hwℓ, arg2 hw hwℓ, hθ1, hθ1]
  · simp
  · have : -1 ≤ (y - ℓ) / w := by rw [le_div_iff₀ hw]; linarith
    linarith
  · have : 2 ≤ y / w := by rw [le_div_iff₀ hw]; linarith
    linarith

include hθ0 hθ1 in
theorem bb_one (y : ℝ) (hy1 : 2 * w ≤ y) (hy2 : y ≤ ℓ - 2 * w) : bb θ w ℓ y = 1 := by
  unfold bb
  rw [arg1 hw hwℓ, arg2 hw hwℓ, hθ1, hθ0]
  · simp
  · have : (y - ℓ) / w ≤ -2 := by rw [div_le_iff₀ hw]; linarith
    linarith
  · have : 2 ≤ y / w := by rw [le_div_iff₀ hw]; linarith
    linarith

include hθ0 hθ1 hθm in
theorem bb_mem (y : ℝ) : 0 ≤ bb θ w ℓ y ∧ bb θ w ℓ y ≤ 1 := by
  unfold bb
  rw [arg1 hw hwℓ, arg2 hw hwℓ]
  rcases lt_or_ge y (2 * w) with h | h
  · rw [hθ0 ((y - ℓ) / w + 2)]
    · have := hθm (y / w - 1); constructor <;> linarith
    · have : (y - ℓ) / w ≤ -2 := by rw [div_le_iff₀ hw]; linarith
      linarith
  · rw [hθ1 (y / w - 1)]
    · have := hθm ((y - ℓ) / w + 2); constructor <;> linarith
    · have : 2 ≤ y / w := by rw [le_div_iff₀ hw]; linarith
      linarith

include hθs in
theorem bb_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bb θ w ℓ) := by
  unfold bb
  apply ContDiff.sub
  · exact hθs.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)
  · exact hθs.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)

include hθs hθd in
theorem bb_deriv (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    |iteratedDeriv n (bb θ w ℓ) y| ≤ 2 * A * (B / w) ^ n *
      (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m) := by
  have hs1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => θ (w⁻¹ * y + (-1))) :=
    hθs.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)
  have hs2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => θ (w⁻¹ * y + (2 - ℓ / w))) :=
    hθs.comp (contDiff_const.mul contDiff_id |>.add contDiff_const)
  have : iteratedDeriv n (bb θ w ℓ) y = iteratedDeriv n (fun y => θ (w⁻¹ * y + (-1))) y
      - iteratedDeriv n (fun y => θ (w⁻¹ * y + (2 - ℓ / w))) y := by
    have := iteratedDeriv_sub (n := n) (x := y) ((cdn hs1 n).contDiffAt) ((cdn hs2 n).contDiffAt)
    exact this
  rw [this, iteratedDeriv_affine hθs, iteratedDeriv_affine hθs]
  have hwn : 0 ≤ (w⁻¹) ^ n := by positivity
  have e1 := hθd n hn (w⁻¹ * y + (-1))
  have e2 := hθd n hn (w⁻¹ * y + (2 - ℓ / w))
  have hB : (B / w) ^ n = w⁻¹ ^ n * B ^ n := by rw [div_eq_mul_inv, mul_pow, mul_comm]
  calc |w⁻¹ ^ n * iteratedDeriv n θ (w⁻¹ * y + -1) -
        w⁻¹ ^ n * iteratedDeriv n θ (w⁻¹ * y + (2 - ℓ / w))|
      ≤ |w⁻¹ ^ n * iteratedDeriv n θ (w⁻¹ * y + -1)| +
        |w⁻¹ ^ n * iteratedDeriv n θ (w⁻¹ * y + (2 - ℓ / w))| := abs_sub _ _
    _ = w⁻¹ ^ n * |iteratedDeriv n θ (w⁻¹ * y + -1)| +
        w⁻¹ ^ n * |iteratedDeriv n θ (w⁻¹ * y + (2 - ℓ / w))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hwn]
    _ ≤ w⁻¹ ^ n * (A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m)) +
        w⁻¹ ^ n * (A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m)) := by
          gcongr
    _ = 2 * A * (B / w) ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m) := by rw [hB]; ring

end


/-- the `2π`-periodization of `bb` -/
noncomputable def bper (θ : ℝ → ℝ) (w ℓ : ℝ) (y : ℝ) : ℝ :=
  bb θ w ℓ (toIcoMod Real.two_pi_pos 0 y)

section
variable {θ : ℝ → ℝ} {A B : ℝ} {m : ℕ}
  (hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθ0 : ∀ x : ℝ, x ≤ 0 → θ x = 0)
  (hθ1 : ∀ x : ℝ, 1 ≤ x → θ x = 1) (hθm : ∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1)
  (hθd : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv n θ x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m))
  {w ℓ : ℝ} (hw : 0 < w) (hwℓ : 4 * w ≤ ℓ) (hℓ : ℓ < 2 * Real.pi)
include hw hwℓ hℓ

theorem bper_of_mem (y : ℝ) (hy : y ∈ Set.Ico 0 (2 * Real.pi)) : bper θ w ℓ y = bb θ w ℓ y := by
  unfold bper
  congr 1
  rw [toIcoMod_eq_iff]
  refine ⟨by simpa using hy, 0, by simp⟩

include hθ0 hθ1 in
theorem bper_eq (y : ℝ) (j : ℤ) (h1 : ℓ - w - 2 * Real.pi < y - j * (2 * Real.pi))
    (h2 : y - j * (2 * Real.pi) < ℓ) : bper θ w ℓ y = bb θ w ℓ (y - j * (2 * Real.pi)) := by
  unfold bper
  rcases le_or_gt 0 (y - j * (2 * Real.pi)) with h | h
  · congr 1
    rw [toIcoMod_eq_iff]
    refine ⟨⟨h, by linarith⟩, j, by simp [zsmul_eq_mul]⟩
  · have ht : toIcoMod Real.two_pi_pos 0 y = y - j * (2 * Real.pi) + 2 * Real.pi := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by linarith, by linarith⟩, j - 1, by push_cast; simp [zsmul_eq_mul]; ring⟩
    rw [ht, bb_right hθ0 hθ1 hw hwℓ _ (by linarith), bb_left hθ0 hθ1 hw hwℓ _ (by linarith)]

theorem exists_j (y : ℝ) : ∃ j : ℤ, ℓ - w - 2 * Real.pi < y - j * (2 * Real.pi) ∧
    y - j * (2 * Real.pi) < ℓ := by
  have hmem := toIcoMod_mem_Ico' Real.two_pi_pos y
  obtain ⟨z, hz⟩ := ((toIcoMod_eq_iff Real.two_pi_pos (a := 0) (b := y)
    (c := toIcoMod Real.two_pi_pos 0 y)).1 rfl).2
  rw [zsmul_eq_mul] at hz
  simp only [Set.mem_Ico] at hmem
  rcases lt_or_ge (toIcoMod Real.two_pi_pos 0 y) ℓ with h | h
  · refine ⟨z, ?_, ?_⟩ <;> linarith
  · refine ⟨z + 1, ?_, ?_⟩ <;> push_cast <;> nlinarith [Real.pi_pos]

end


section
variable {θ : ℝ → ℝ} {A B : ℝ} {m : ℕ}
  (hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθ0 : ∀ x : ℝ, x ≤ 0 → θ x = 0)
  (hθ1 : ∀ x : ℝ, 1 ≤ x → θ x = 1) (hθm : ∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1)
  (hθd : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv n θ x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m))
  {w ℓ : ℝ} (hw : 0 < w) (hwℓ : 4 * w ≤ ℓ) (hℓ : ℓ < 2 * Real.pi)
include hw hwℓ hℓ hθ0 hθ1

theorem bper_ev (y₀ : ℝ) : ∃ c : ℝ, bper θ w ℓ =ᶠ[nhds y₀] fun y => bb θ w ℓ (1 * y + c) := by
  obtain ⟨j, h1, h2⟩ := exists_j hw hwℓ hℓ y₀
  refine ⟨-(j * (2 * Real.pi)), ?_⟩
  have hopen : IsOpen {y : ℝ | ℓ - w - 2 * Real.pi < y - j * (2 * Real.pi) ∧
      y - j * (2 * Real.pi) < ℓ} :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
      (isOpen_lt (continuous_id.sub continuous_const) continuous_const)
  filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with y hy
  rw [bper_eq hθ0 hθ1 hw hwℓ hℓ y j hy.1 hy.2]
  congr 1; ring

include hθs in
theorem bper_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bper θ w ℓ) := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  obtain ⟨c, hc⟩ := bper_ev hθ0 hθ1 hw hwℓ hℓ y₀
  have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => bb θ w ℓ (1 * y + c)) :=
    (bb_smooth hθs hw hwℓ).comp (contDiff_const.mul contDiff_id |>.add contDiff_const)
  exact this.contDiffAt.congr_of_eventuallyEq hc

include hθs hθd in
theorem bper_deriv (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    |iteratedDeriv n (bper θ w ℓ) y| ≤ 2 * A * (B / w) ^ n *
      (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m) := by
  obtain ⟨c, hc⟩ := bper_ev hθ0 hθ1 hw hwℓ hℓ y
  rw [hc.iteratedDeriv_eq n, iteratedDeriv_affine (bb_smooth hθs hw hwℓ), one_pow, one_mul]
  exact bb_deriv hθs hθd hw hwℓ n hn _

include hθm in
theorem bper_mem (y : ℝ) : 0 ≤ bper θ w ℓ y ∧ bper θ w ℓ y ≤ 1 :=
  bb_mem hθ0 hθ1 hθm hw hwℓ _

theorem bper_periodic (y : ℝ) : bper θ w ℓ (y + 2 * Real.pi) = bper θ w ℓ y := by
  unfold bper; rw [toIcoMod_add_right]

theorem bper_one (y : ℝ) (h1 : 2 * w ≤ y) (h2 : y ≤ ℓ - 2 * w) : bper θ w ℓ y = 1 := by
  rw [bper_of_mem hw hwℓ hℓ y ⟨by linarith, by linarith⟩]
  exact bb_one hθ0 hθ1 hw hwℓ y h1 h2

theorem bper_supp (y : ℝ) (h : bper θ w ℓ y ≠ 0) :
    toIcoMod Real.two_pi_pos 0 y ∈ Set.Icc 0 ℓ := by
  have hmem := toIcoMod_mem_Ico' Real.two_pi_pos y
  refine ⟨hmem.1, ?_⟩
  by_contra hc
  exact h (bb_right hθ0 hθ1 hw hwℓ _ (by push Not at hc; linarith))

theorem bper_zero_of_mem (y : ℝ) (hy : y ∈ Set.Ico 0 (2 * Real.pi)) (hy' : y ∉ Set.Icc 0 ℓ) :
    bper θ w ℓ y = 0 := by
  rw [bper_of_mem hw hwℓ hℓ y hy]
  apply bb_right hθ0 hθ1 hw hwℓ
  simp only [Set.mem_Icc, not_and, not_le] at hy'
  linarith [hy' hy.1]

end


theorem fderiv_prod_single {d : ℕ} (c : ℝ) (h : Fin d → ℝ → ℝ)
    (hh : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (h k)) (x : Fin d → ℝ) (i : Fin d) :
    fderiv ℝ (fun x : Fin d → ℝ => c * ∏ k, h k (x k)) x (Pi.single i 1) =
      c * ∏ k, (if k = i then deriv (h k) (x k) else h k (x k)) := by
  set F : (Fin d → ℝ) → ℝ := fun x => c * ∏ k, h k (x k) with hF
  have hdiff : DifferentiableAt ℝ F x := by
    have : ContDiff ℝ 1 F := by
      apply ContDiff.mul contDiff_const
      apply contDiff_prod
      intro k _
      exact ((hh k).of_le (by exact_mod_cast le_top)).comp (contDiff_apply ℝ ℝ k)
    exact (this.differentiable one_ne_zero) x
  have h1 : HasDerivAt (fun t => F (Function.update x i t)) (fderiv ℝ F x (Pi.single i 1)) (x i) := by
    have hout : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact hdiff.hasFDerivAt
    exact hout.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  set C := c * ∏ k ∈ Finset.univ.erase i, h k (x k) with hC
  have hfun : (fun t => F (Function.update x i t)) = fun t => C * h i t := by
    funext t
    simp only [hF, hC]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hdi : DifferentiableAt ℝ (h i) (x i) :=
    (((hh i).of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 (h i)).differentiable one_ne_zero) _
  have h2 : HasDerivAt (fun t => F (Function.update x i t)) (C * deriv (h i) (x i)) (x i) := by
    rw [hfun]; exact hdi.hasDerivAt.const_mul C
  rw [h1.unique h2, hC, mul_assoc]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [if_neg (Finset.ne_of_mem_erase hk)]

theorem iterPartial_prod {d : ℕ} (c : ℝ) (g : Fin d → ℝ → ℝ)
    (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) (l : List (Fin d)) :
    iterPartial l (fun x => c * ∏ k, g k (x k)) =
      fun x => c * ∏ k, iteratedDeriv (l.count k) (g k) (x k) := by
  induction l with
  | nil => funext x; simp [iterPartial]
  | cons i l ih =>
    funext x
    simp only [iterPartial]
    rw [ih]
    have hh : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv (l.count k) (g k)) := by
      intro k
      rw [iteratedDeriv_eq_iterate]; exact (hg k).iterate_deriv _
    rw [fderiv_prod_single c _ hh x i]
    congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [List.count_cons]
    by_cases hki : k = i
    · subst hki; simp [iteratedDeriv_succ]
    · rw [if_neg hki]
      have : (i == k) = false := by simpa using (Ne.symm hki)
      simp [this]

theorem count_flat {d : ℕ} (a : Fin d → ℕ) (k : Fin d) :
    ((List.finRange d).flatMap (fun i => List.replicate (a i) i)).count k = a k := by
  simp [List.count_flatMap, List.count_replicate, Function.comp_def, ← Fin.sum_univ_def]

theorem partialDeriv_prod {d : ℕ} (c : ℝ) (g : Fin d → ℝ → ℝ)
    (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k)) (a : Fin d → ℕ) (x : Fin d → ℝ) :
    partialDeriv a (fun x => c * ∏ k, g k (x k)) x =
      c * ∏ k, iteratedDeriv (a k) (g k) (x k) := by
  unfold partialDeriv
  rw [iterPartial_prod c g hg]
  simp only [count_flat]


theorem gevrey_prod {d : ℕ} (s L K ρ : ℝ) (hs : 1 ≤ s) (hL : 1 ≤ L) (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hKρ : K * ρ * L ≤ 1 / 2) (g : Fin d → ℝ → ℝ)
    (hg : ∀ k, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g k))
    (hgb : ∀ k n y, |iteratedDeriv n (g k) y| ≤ K ^ n * (n.factorial : ℝ) ^ s) :
    InDotGevrey s (1 / 2) ρ (fun x => -L * ∏ k, g k (x k)) := by
  intro a ha x
  rw [partialDeriv_prod (-L) g hg a x]
  have hsum : 1 ≤ ∑ i, a i := by
    by_contra h
    push Not at h
    apply ha
    funext i
    have : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    simp; omega
  have hfac : ((∏ i, (a i).factorial : ℕ) : ℝ) ^ s = ∏ i, ((a i).factorial : ℝ) ^ s := by
    push_cast
    rw [Real.finsetProd_rpow]
    intro i _; positivity
  rw [hfac]
  have hb : |∏ k, iteratedDeriv (a k) (g k) (x k)| ≤ ∏ k, (K ^ (a k) * ((a k).factorial : ℝ) ^ s) := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod (fun k _ => abs_nonneg _) (fun k _ => hgb k (a k) (x k))
  have hprod : ∏ k, (K ^ (a k) * ((a k).factorial : ℝ) ^ s) =
      K ^ (∑ i, a i) * ∏ k, ((a k).factorial : ℝ) ^ s := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hP : 0 ≤ ∏ k, ((a k).factorial : ℝ) ^ s := Finset.prod_nonneg (fun k _ => by positivity)
  have hKρ1 : K * ρ ≤ 1 := by
    have : K * ρ ≤ K * ρ * L := le_mul_of_one_le_right (by positivity) hL
    linarith
  have hpow : (K * ρ) ^ (∑ i, a i) ≤ K * ρ := by
    calc (K * ρ) ^ (∑ i, a i) ≤ (K * ρ) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) hKρ1 hsum
      _ = K * ρ := pow_one _
  rw [abs_mul, abs_neg, abs_of_pos (by linarith : (0:ℝ) < L)]
  calc L * |∏ k, iteratedDeriv (a k) (g k) (x k)| * ρ ^ (∑ i, a i)
      ≤ L * (K ^ (∑ i, a i) * ∏ k, ((a k).factorial : ℝ) ^ s) * ρ ^ (∑ i, a i) := by
        rw [← hprod]; gcongr
    _ = L * (K * ρ) ^ (∑ i, a i) * ∏ k, ((a k).factorial : ℝ) ^ s := by rw [mul_pow]; ring
    _ ≤ L * (K * ρ) * ∏ k, ((a k).factorial : ℝ) ^ s := by gcongr
    _ ≤ 1 / 2 * ∏ k, ((a k).factorial : ℝ) ^ s := by
        apply mul_le_mul_of_nonneg_right _ hP; linarith


theorem toTorus_continuous {d : ℕ} : Continuous (toTorus (d := d)) := by
  unfold toTorus; fun_prop

theorem toTorus_measurable {d : ℕ} : Measurable (toTorus (d := d)) :=
  toTorus_continuous.measurable

theorem mp_toTorus {d : ℕ} :
    MeasurePreserving (toTorus (d := d)) (volume.restrict (periodCube d)) volume := by
  have h1 : ∀ _ : Fin d, MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Set.Ico 0 (2 * Real.pi))) volume := by
    intro _
    have := AddCircle.measurePreserving_mk (2 * Real.pi) 0
    rw [zero_add] at this
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  have := measurePreserving_pi (fun _ : Fin d => volume.restrict (Set.Ico 0 (2 * Real.pi)))
    (fun _ => volume) h1
  unfold periodCube toTorus
  rw [volume_pi, Measure.restrict_pi_pi]
  exact this

theorem toTorus_injOn {d : ℕ} : Set.InjOn (toTorus (d := d)) (periodCube d) := by
  intro x hx y hy hxy
  funext i
  have h := congrFun hxy i
  simp only [toTorus] at h
  have hx' : x i ∈ Set.Ico 0 (0 + 2 * Real.pi) := by rw [zero_add]; exact hx i (Set.mem_univ _)
  have hy' : y i ∈ Set.Ico 0 (0 + 2 * Real.pi) := by rw [zero_add]; exact hy i (Set.mem_univ _)
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hy').1 h

theorem coe_toIcoMod' (t : ℝ) :
    ((toIcoMod Real.two_pi_pos 0 t : ℝ) : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) := by
  rw [← self_sub_toIcoDiv_zsmul, AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, sub_zero]

theorem preimage_image_inter {d : ℕ} (S : Set (Fin d → ℝ)) (hS : S ⊆ periodCube d) :
    toTorus ⁻¹' (toTorus '' S) ∩ periodCube d = S := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hx⟩
    rwa [← toTorus_injOn (hS hy) hx hyx]
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, hS hx⟩

theorem volume_image {d : ℕ} (S : Set (Fin d → ℝ)) (hS : S ⊆ periodCube d)
    (hm : MeasurableSet (toTorus '' S)) : volume (toTorus '' S) = volume S := by
  rw [← mp_toTorus.measure_preimage hm.nullMeasurableSet, Measure.restrict_apply
    (toTorus_measurable hm), preimage_image_inter S hS]

theorem gibbs_apply {d : ℕ} (V : (Fin d → ℝ) → ℝ) (A : Set (Torus d)) (hA : MeasurableSet A) :
    gibbs V A = ∫⁻ x in toTorus ⁻¹' A ∩ periodCube d,
      ENNReal.ofReal (Real.exp (-V x) / partitionFn V) := by
  unfold gibbs
  rw [Measure.map_apply toTorus_measurable hA, withDensity_apply _ (toTorus_measurable hA),
    Measure.restrict_restrict (toTorus_measurable hA)]


/-- the bump potential -/
noncomputable def V0 (θ : ℝ → ℝ) (w ℓ α : ℝ) (d : ℕ) : (Fin d → ℝ) → ℝ :=
  fun x => -Real.log α * ∏ k, bper θ w ℓ (x k)

/-- the closed cell -/
def box (d : ℕ) (ℓ : ℝ) : Set (Fin d → ℝ) := Set.Icc 0 (fun _ => ℓ)

section
variable {θ : ℝ → ℝ} {A B : ℝ} {m : ℕ}
  (hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθ0 : ∀ x : ℝ, x ≤ 0 → θ x = 0)
  (hθ1 : ∀ x : ℝ, 1 ≤ x → θ x = 1) (hθm : ∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1)
  (hθd : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      |iteratedDeriv n θ x| ≤ A * B ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m))
  {w ℓ : ℝ} (hw : 0 < w) (hwℓ : 4 * w ≤ ℓ) (hℓ : ℓ < 2 * Real.pi)
  {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
include hw hwℓ hℓ hθ0 hθ1

theorem shift_eq (g : Fin d → ℝ) :
    (fun x => V0 θ w ℓ α d (x - g)) =
      fun x => -Real.log α * ∏ k, (fun y => bper θ w ℓ (y - g k)) (x k) := by
  funext x; simp [V0]

theorem shift_periodic (g : Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    V0 θ w ℓ α d (x + Pi.single i (2 * Real.pi) - g) = V0 θ w ℓ α d (x - g) := by
  unfold V0
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split_ifs with h
  · rw [add_sub_right_comm]; exact bper_periodic hθ0 hθ1 hw hwℓ hℓ _
  · simp

include hθs in
theorem shift_smooth (g : Fin d → ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => V0 θ w ℓ α d (x - g)) := by
  rw [shift_eq hθ0 hθ1 hw hwℓ hℓ g]
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro k _
  exact (bper_smooth hθs hθ0 hθ1 hw hwℓ hℓ).comp
    ((contDiff_apply ℝ ℝ k).sub contDiff_const)

include hθm hα in
theorem V0_mem (x : Fin d → ℝ) : -Real.log α ≤ V0 θ w ℓ α d x ∧ V0 θ w ℓ α d x ≤ 0 := by
  have hL : 0 ≤ Real.log α := Real.log_nonneg hα
  have h0 : 0 ≤ ∏ k, bper θ w ℓ (x k) :=
    Finset.prod_nonneg (fun k _ => (bper_mem hθ0 hθ1 hθm hw hwℓ hℓ _).1)
  have h1 : ∏ k, bper θ w ℓ (x k) ≤ 1 :=
    Finset.prod_le_one (fun k _ => (bper_mem hθ0 hθ1 hθm hw hwℓ hℓ _).1)
      (fun k _ => (bper_mem hθ0 hθ1 hθm hw hwℓ hℓ _).2)
  unfold V0
  constructor <;> nlinarith

include hθs hθm hθd hα in
theorem shift_mem_class (s ρ : ℝ) (hs : 1 + 1 / (m : ℝ) ≤ s) (hρ : 0 < ρ)
    (hA : 1 ≤ A) (hB : 0 < B) (hLα : 1 ≤ Real.log α)
    (hKρ : 2 * A * B / w * ρ * Real.log α ≤ 1 / 2) (g : Fin d → ℝ) :
    (fun x => V0 θ w ℓ α d (x - g)) ∈ GibbsClass d s α (1 / 2) ρ := by
  have hs1 : 1 ≤ s := by
    have : (0:ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  refine ⟨⟨shift_smooth hθs hθ0 hθ1 hw hwℓ hℓ g, ?_⟩, ?_, ?_⟩
  · intro x i
    exact shift_periodic hθ0 hθ1 hw hwℓ hℓ g x i
  · rw [shift_eq hθ0 hθ1 hw hwℓ hℓ g]
    refine gevrey_prod (d := d) s (Real.log α) (2 * A * B / w) ρ hs1 hLα (by positivity) hρ hKρ
      (fun k y => bper θ w ℓ (y - g k)) ?_ ?_
    · intro k
      exact (bper_smooth hθs hθ0 hθ1 hw hwℓ hℓ).comp (contDiff_id.sub contDiff_const)
    · intro k n y
      have heq : iteratedDeriv n (fun y => bper θ w ℓ (y - g k)) y =
          iteratedDeriv n (bper θ w ℓ) (y - g k) := by
        have := iteratedDeriv_affine (bper_smooth hθs hθ0 hθ1 hw hwℓ hℓ) 1 (-g k) n y
        simp only [one_mul, one_pow] at this
        simpa [sub_eq_add_neg] using this
      rw [heq]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
          Real.one_rpow, mul_one]
        have := bper_mem hθ0 hθ1 hθm hw hwℓ hℓ (y - g k)
        rw [abs_le]; constructor <;> linarith
      · have h1 := bper_deriv hθs hθ0 hθ1 hθd hw hwℓ hℓ n hn (y - g k)
        have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
        have hf2 : (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m) ≤ (n.factorial : ℝ) ^ s :=
          Real.rpow_le_rpow_of_exponent_le hfac hs
        have h2A : 2 * A ≤ (2 * A) ^ n := le_self_pow₀ (by linarith) (by omega)
        have hK : (2 * A * B / w) ^ n = (2 * A) ^ n * (B / w) ^ n := by
          rw [mul_div_assoc, mul_pow]
        rw [hK]
        calc |iteratedDeriv n (bper θ w ℓ) (y - g k)|
            ≤ 2 * A * (B / w) ^ n * (n.factorial : ℝ) ^ (1 + (1 : ℝ) / m) := h1
          _ ≤ (2 * A) ^ n * (B / w) ^ n * (n.factorial : ℝ) ^ s := by
            gcongr
  · intro x y
    have h1 := V0_mem hθ0 hθ1 hθm hw hwℓ hℓ hα (x - g)
    have h2 := V0_mem hθ0 hθ1 hθm hw hwℓ hℓ hα (y - g)
    show V0 θ w ℓ α d (x - g) - V0 θ w ℓ α d (y - g) ≤ Real.log α
    linarith

end


theorem box_sub {d : ℕ} {ℓ : ℝ} (hℓ : ℓ < 2 * Real.pi) : box d ℓ ⊆ periodCube d :=
  fun x hx i _ => ⟨hx.1 i, lt_of_le_of_lt (hx.2 i) hℓ⟩

theorem cube_sub {d : ℕ} : periodCube d ⊆ Set.Icc 0 (fun _ => 2 * Real.pi) :=
  fun x hx => ⟨fun i => (hx i (Set.mem_univ i)).1, fun i => (hx i (Set.mem_univ i)).2.le⟩

theorem cube_meas {d : ℕ} : MeasurableSet (periodCube d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem cube_real {d : ℕ} : volume.real (periodCube d) = (2 * Real.pi) ^ d := by
  rw [measureReal_def]
  unfold periodCube
  rw [Real.volume_pi_Ico_toReal (fun _ => by positivity)]
  simp

theorem box_real {d : ℕ} (a b : ℝ) (hab : a ≤ b) :
    volume.real (Set.Icc (fun _ : Fin d => a) (fun _ => b)) = (b - a) ^ d := by
  rw [measureReal_def, Real.volume_Icc_pi_toReal (fun _ => hab)]
  simp

/-- excess mass of the bump on its cell -/
noncomputable def bumpI (θ : ℝ → ℝ) (w ℓ α : ℝ) (d : ℕ) : ℝ :=
  ∫ x in box d ℓ, (Real.exp (-V0 θ w ℓ α d x) - 1)

section
variable {θ : ℝ → ℝ} {A B : ℝ} {m : ℕ}
  (hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθ0 : ∀ x : ℝ, x ≤ 0 → θ x = 0)
  (hθ1 : ∀ x : ℝ, 1 ≤ x → θ x = 1) (hθm : ∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1)
  {w ℓ : ℝ} (hw : 0 < w) (hwℓ : 4 * w ≤ ℓ) (hℓ : ℓ < 2 * Real.pi)
  {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
include hw hwℓ hℓ hθ0 hθ1

theorem V0_flat (x : Fin d → ℝ) (hx : toTorus x ∉ toTorus '' box d ℓ) : V0 θ w ℓ α d x = 0 := by
  by_contra h
  have hp : ∏ k, bper θ w ℓ (x k) ≠ 0 := by
    intro h0; apply h; simp [V0, h0]
  rw [Finset.prod_ne_zero_iff] at hp
  apply hx
  refine ⟨fun k => toIcoMod Real.two_pi_pos 0 (x k), ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
  · exact (bper_supp hθ0 hθ1 hw hwℓ hℓ _ (hp k (Finset.mem_univ k))).1
  · exact (bper_supp hθ0 hθ1 hw hwℓ hℓ _ (hp k (Finset.mem_univ k))).2
  · funext k
    simp only [toTorus]
    exact coe_toIcoMod' (x k)

theorem V0_out (x : Fin d → ℝ) (hx : x ∈ periodCube d) (hx' : x ∉ box d ℓ) :
    V0 θ w ℓ α d x = 0 := by
  apply V0_flat hθ0 hθ1 hw hwℓ hℓ
  rintro ⟨y, hy, hyx⟩
  exact hx' (toTorus_injOn (box_sub hℓ hy) hx hyx ▸ hy)

theorem V0_plateau (x : Fin d → ℝ) (hx : x ∈ Set.Icc (fun _ : Fin d => 2 * w) (fun _ => ℓ - 2 * w)) :
    V0 θ w ℓ α d x = -Real.log α := by
  unfold V0
  rw [Finset.prod_eq_one, mul_one]
  intro k _
  exact bper_one hθ0 hθ1 hw hwℓ hℓ _ (hx.1 k) (hx.2 k)

include hθs in
theorem V0_cont : Continuous (V0 θ w ℓ α d) := by
  have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (V0 θ w ℓ α d) := by
    unfold V0
    apply ContDiff.mul contDiff_const
    apply contDiff_prod
    intro k _
    exact (bper_smooth hθs hθ0 hθ1 hw hwℓ hℓ).comp (contDiff_apply ℝ ℝ k)
  exact this.continuous

include hθs in
theorem u_int (S : Set (Fin d → ℝ)) (hS : S ⊆ Set.Icc 0 (fun _ => 2 * Real.pi)) :
    IntegrableOn (fun x => Real.exp (-V0 θ w ℓ α d x)) S := by
  have hc : Continuous (fun x => Real.exp (-V0 θ w ℓ α d x)) :=
    Real.continuous_exp.comp (V0_cont hθs hθ0 hθ1 hw hwℓ hℓ).neg
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set hS

include hθs in
theorem int_cube : ∫ x in periodCube d, Real.exp (-V0 θ w ℓ α d x) =
    (2 * Real.pi) ^ d + bumpI θ w ℓ α d := by
  have hi := u_int hθs hθ0 hθ1 hw hwℓ hℓ (d := d) (α := α) (periodCube d) cube_sub
  have h1 : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) (periodCube d) :=
    (integrableOn_const (by
      exact (measure_mono cube_sub).trans_lt (by rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)) |>.ne))
  have : ∫ x in periodCube d, Real.exp (-V0 θ w ℓ α d x) =
      ∫ x in periodCube d, ((1 : ℝ) + (Real.exp (-V0 θ w ℓ α d x) - 1)) := by
    congr 1; funext x; ring
  have h2 : IntegrableOn (fun x => Real.exp (-V0 θ w ℓ α d x) - 1) (periodCube d) := hi.sub h1
  rw [this, integral_add h1 h2, setIntegral_const, cube_real, smul_eq_mul, mul_one]
  congr 1
  unfold bumpI
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero cube_meas (box_sub hℓ)
  intro x hx
  rw [V0_out hθ0 hθ1 hw hwℓ hℓ x hx.1 hx.2]; simp

include hθs in
theorem int_box : ∫ x in box d ℓ, Real.exp (-V0 θ w ℓ α d x) = ℓ ^ d + bumpI θ w ℓ α d := by
  have hsub : box d ℓ ⊆ Set.Icc 0 (fun _ => 2 * Real.pi) := (box_sub hℓ).trans cube_sub
  have hi := u_int hθs hθ0 hθ1 hw hwℓ hℓ (d := d) (α := α) (box d ℓ) hsub
  have h1 : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) (box d ℓ) :=
    (integrableOn_const (by
      unfold box; rw [Real.volume_Icc_pi]; exact (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne))
  have : ∫ x in box d ℓ, Real.exp (-V0 θ w ℓ α d x) =
      ∫ x in box d ℓ, ((1 : ℝ) + (Real.exp (-V0 θ w ℓ α d x) - 1)) := by
    congr 1; funext x; ring
  have hℓ0 : 0 ≤ ℓ := by linarith
  have h2 : IntegrableOn (fun x => Real.exp (-V0 θ w ℓ α d x) - 1) (box d ℓ) := hi.sub h1
  rw [this, integral_add h1 h2, setIntegral_const, smul_eq_mul, mul_one]
  unfold box; rw [show (0 : Fin d → ℝ) = fun _ => (0:ℝ) from rfl, box_real 0 ℓ hℓ0, sub_zero]; rfl

include hθs hθm hα in
theorem bumpI_ge : (α - 1) * (ℓ - 4 * w) ^ d ≤ bumpI θ w ℓ α d := by
  have hsub : box d ℓ ⊆ Set.Icc 0 (fun _ => 2 * Real.pi) := (box_sub hℓ).trans cube_sub
  have hi := u_int hθs hθ0 hθ1 hw hwℓ hℓ (d := d) (α := α) (box d ℓ) hsub
  have h1 : IntegrableOn (fun _ : Fin d → ℝ => (1 : ℝ)) (box d ℓ) :=
    (integrableOn_const (by
      unfold box; rw [Real.volume_Icc_pi]; exact (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne))
  have hP : Set.Icc (fun _ : Fin d => 2 * w) (fun _ => ℓ - 2 * w) ⊆ box d ℓ :=
    fun x hx => ⟨fun i => by have := hx.1 i; simp only [Pi.zero_apply]; linarith,
      fun i => by have := hx.2 i; simp only; linarith⟩
  unfold bumpI
  calc (α - 1) * (ℓ - 4 * w) ^ d
      = ∫ x in Set.Icc (fun _ : Fin d => 2 * w) (fun _ => ℓ - 2 * w), (α - 1) := by
        rw [setIntegral_const, box_real _ _ (by linarith), smul_eq_mul, mul_comm]; ring_nf
    _ = ∫ x in Set.Icc (fun _ : Fin d => 2 * w) (fun _ => ℓ - 2 * w),
          (Real.exp (-V0 θ w ℓ α d x) - 1) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        show α - 1 = Real.exp (-V0 θ w ℓ α d x) - 1
        rw [V0_plateau hθ0 hθ1 hw hwℓ hℓ x hx, neg_neg, Real.exp_log (by linarith)]
    _ ≤ ∫ x in box d ℓ, (Real.exp (-V0 θ w ℓ α d x) - 1) := by
        apply setIntegral_mono_set (hi.sub h1)
        · apply Filter.Eventually.of_forall
          intro x
          have := V0_mem hθ0 hθ1 hθm hw hwℓ hℓ hα (d := d) x
          show (0:ℝ) ≤ Real.exp (-V0 θ w ℓ α d x) - 1
          have h3 := Real.one_le_exp (x := -V0 θ w ℓ α d x) (by linarith [this.2])
          linarith
        · exact Filter.Eventually.of_forall hP

end


section
variable {θ : ℝ → ℝ} {A B : ℝ} {m : ℕ}
  (hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ) (hθ0 : ∀ x : ℝ, x ≤ 0 → θ x = 0)
  (hθ1 : ∀ x : ℝ, 1 ≤ x → θ x = 1) (hθm : ∀ x : ℝ, 0 ≤ θ x ∧ θ x ≤ 1)
  {w ℓ : ℝ} (hw : 0 < w) (hwℓ : 4 * w ≤ ℓ) (hℓ : ℓ < 2 * Real.pi)
  {d : ℕ} {α : ℝ} (hα : 1 ≤ α)
include hw hwℓ hℓ hθ0 hθ1 hθs

theorem Z_eq : partitionFn (V0 θ w ℓ α d) = (2 * Real.pi) ^ d + bumpI θ w ℓ α d :=
  int_cube hθs hθ0 hθ1 hw hwℓ hℓ

theorem lint_eq (S : Set (Fin d → ℝ)) (hS : S ⊆ Set.Icc 0 (fun _ => 2 * Real.pi))
    (hZ : 0 < partitionFn (V0 θ w ℓ α d)) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-V0 θ w ℓ α d x) / partitionFn (V0 θ w ℓ α d)) =
      ENNReal.ofReal ((∫ x in S, Real.exp (-V0 θ w ℓ α d x)) / partitionFn (V0 θ w ℓ α d)) := by
  have hi := (u_int hθs hθ0 hθ1 hw hwℓ hℓ (d := d) (α := α) S hS).div_const
    (partitionFn (V0 θ w ℓ α d))
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun x => div_nonneg (Real.exp_pos _).le hZ.le)), integral_div]

include hθm hα in
theorem bump_pkg (hd : d ≠ 0) (hα1 : 1 < α) (hw4 : 4 * w < ℓ) :
    IsBump (V0 θ w ℓ α d) (toTorus '' box d ℓ)
      ((ℓ ^ d + bumpI θ w ℓ α d) / ((2 * Real.pi) ^ d + bumpI θ w ℓ α d))
      (1 / ((2 * Real.pi) ^ d + bumpI θ w ℓ α d)) := by
  have hI0 : (α - 1) * (ℓ - 4 * w) ^ d ≤ bumpI θ w ℓ α d :=
    bumpI_ge hθs hθ0 hθ1 hθm hw hwℓ hℓ hα
  have hIpos : 0 < bumpI θ w ℓ α d :=
    lt_of_lt_of_le (mul_pos (by linarith) (pow_pos (by linarith) d)) hI0
  have hℓ0 : 0 < ℓ := by linarith
  have hP : 0 < (2 * Real.pi) ^ d := by positivity
  have hℓP : ℓ ^ d < (2 * Real.pi) ^ d := pow_lt_pow_left₀ hℓ hℓ0.le hd
  have hℓd : 0 < ℓ ^ d := pow_pos hℓ0 d
  have hZ := Z_eq hθs hθ0 hθ1 hw hwℓ hℓ (d := d) (α := α)
  have hZp : 0 < partitionFn (V0 θ w ℓ α d) := by rw [hZ]; linarith
  have hcl : IsClosed (toTorus '' box d ℓ) :=
    (isCompact_Icc.image toTorus_continuous).isClosed
  have hm : MeasurableSet (toTorus '' box d ℓ) := hcl.measurableSet
  have hbs : box d ℓ ⊆ periodCube d := box_sub hℓ
  have hvb : volume (box d ℓ) ≠ ⊤ := by
    unfold box; rw [Real.volume_Icc_pi]; exact (ENNReal.prod_lt_top (fun _ _ => ENNReal.ofReal_lt_top)).ne
  have hvr : volume.real (box d ℓ) = ℓ ^ d := by
    unfold box; rw [show (0 : Fin d → ℝ) = fun _ => (0:ℝ) from rfl, box_real 0 ℓ hℓ0.le, sub_zero]
  have hvol : volume (toTorus '' box d ℓ) = ENNReal.ofReal (ℓ ^ d) := by
    rw [volume_image _ hbs hm, ← hvr, ofReal_measureReal hvb]
  have hvolr : (volume (toTorus '' box d ℓ)).toReal = ℓ ^ d := by
    rw [hvol, ENNReal.toReal_ofReal hℓd.le]
  have hZdef : partitionFn (V0 θ w ℓ α d) = ∫ x in periodCube d, Real.exp (-V0 θ w ℓ α d x) := rfl
  refine ⟨hcl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvol]; exact ENNReal.ofReal_pos.mpr hℓd
  · rw [hvol]; exact (ENNReal.ofReal_lt_ofReal_iff hP).mpr hℓP
  · positivity
  · rw [div_lt_one (by linarith)]; linarith
  · positivity
  · constructor
    rw [gibbs_apply _ _ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter,
      lint_eq hθs hθ0 hθ1 hw hwℓ hℓ _ cube_sub hZp, ← hZdef, div_self hZp.ne', ENNReal.ofReal_one]
  · rw [gibbs_apply _ _ hm, preimage_image_inter _ hbs,
      lint_eq hθs hθ0 hθ1 hw hwℓ hℓ _ (hbs.trans cube_sub) hZp,
      int_box hθs hθ0 hθ1 hw hwℓ hℓ, hZ, ENNReal.toReal_ofReal (by positivity)]
  · rw [hvolr, div_lt_div_iff₀ hP (by linarith)]
    nlinarith [mul_pos hIpos (sub_pos.mpr hℓP)]
  · intro x hx
    rw [V0_flat hθ0 hθ1 hw hwℓ hℓ x hx, hZ, neg_zero, Real.exp_zero]

end

theorem vol_box_img {d : ℕ} {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ : ℓ < 2 * Real.pi) :
    (volume (toTorus '' box d ℓ)).toReal = ℓ ^ d := by
  have hcl : IsClosed (toTorus '' box d ℓ) :=
    (isCompact_Icc.image toTorus_continuous).isClosed
  rw [volume_image _ (box_sub hℓ) hcl.measurableSet]
  unfold box; rw [show (0 : Fin d → ℝ) = fun _ => (0:ℝ) from rfl]
  rw [← measureReal_def, box_real 0 ℓ hℓ0.le, sub_zero]

end GevreyGibbsSep.T4

open GevreyGibbsSep in
theorem solution :
    ∀ s : ℝ, 1 < s →
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
    ∀ d : ℕ, 2 * s < (d : ℝ) →
    ∀ ε₀ : ℝ, ε₀ < 1 / 2 →
    ∀ α : ℝ, 1 + 4 / (1 / 2 - ε₀) ≤ α →
    ∀ ρ : ℝ, 0 < ρ →
      c₀ * ((d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s) ≤ 1 / ρ →
      1 / ρ ≤ C₀ * ((d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s) →
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ k : ℕ∞,
      ENNReal.ofReal ((1 - 2 * ε₀) / 16 * (α - 1))
        ≤ (Ncl d k (GibbsClass d s α (1 / 2) ρ) ε : ℝ≥0∞) := by
  intro s hs
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = ⌈1 / (s - 1)⌉₊ := ⟨_, rfl⟩
  have hs1 : 0 < s - 1 := by linarith
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
      rw [hm_def]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  have hsm : 1 + 1 / (m : ℝ) ≤ s := by
    have h1 : 1 / (s - 1) ≤ (m : ℝ) := by rw [hm_def]; exact Nat.le_ceil _
    have h2 : 1 / (m:ℝ) ≤ s - 1 := by
      rw [div_le_iff₀ hmpos]; rw [div_le_iff₀ hs1] at h1; linarith
    linarith
  obtain ⟨θ, A, B, hA, hB, hθs, hθ0, hθ1, hθm, hθd⟩ := gevrey_step m hm1
  refine ⟨32 * A * B / Real.pi, 32 * A * B / Real.pi, by positivity, le_rfl, ?_⟩
  intro d hd ε₀ hε₀ α hα ρ hρ hlow _hup ε hε hεε₀ k
  have hε₀pos : 0 < ε₀ := lt_of_lt_of_le hε hεε₀
  have he : 0 < 1 / 2 - ε₀ := by linarith
  have h4e : 8 ≤ 4 / (1 / 2 - ε₀) := by rw [le_div_iff₀ he]; linarith
  have hα9 : 9 ≤ α := by linarith
  have hX : 4 ≤ (α - 1) * (1 / 2 - ε₀) := by
    have : 4 / (1 / 2 - ε₀) ≤ α - 1 := by linarith
    rwa [div_le_iff₀ he] at this
  have hdR : (2:ℝ) < d := by linarith
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at hdR
  have hdpos : (0:ℝ) < d := by linarith
  have hd1 : (1:ℝ) ≤ d := by linarith
  have hdne : (d:ℝ) ≠ 0 := hdpos.ne'
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = (1 - 1 / (4 * (d:ℝ))) ^ d := ⟨_, rfl⟩
  have hq_small : 1 / (4 * (d:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hq_nn : 0 ≤ 1 / (4 * (d:ℝ)) := by positivity
  have hq34 : 3 / 4 ≤ q := by
    have h := one_add_mul_le_pow (a := -(1 / (4 * (d:ℝ)))) (by linarith) d
    have h' : (d:ℝ) * (-(1 / (4 * (d:ℝ)))) = -1/4 := by field_simp
    rw [hq_def, sub_eq_add_neg]; linarith
  have hq1 : q ≤ 1 := by rw [hq_def]; exact pow_le_one₀ (by linarith) (by linarith)
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = (α - 1) * q := ⟨_, rfl⟩
  have hS34 : 3 / 4 * (α - 1) ≤ S := by rw [hS_def]; nlinarith
  have hSα : S ≤ α - 1 := by rw [hS_def]; nlinarith
  have hS6 : 6 ≤ S := by linarith
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = S ^ ((1:ℝ) / d) := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr_def]; exact Real.one_lt_rpow (by linarith) (by positivity)
  have hr0 : 0 < r := by linarith
  have hrd : r ^ d = S := by
    rw [hr_def, one_div]; exact Real.rpow_inv_natCast_pow (by linarith) hd0
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℝ, ℓ = 2 * Real.pi / r := ⟨_, rfl⟩
  have hℓ0 : 0 < ℓ := by rw [hℓ_def]; exact div_pos Real.two_pi_pos hr0
  have hℓ : ℓ < 2 * Real.pi := by rw [hℓ_def]; exact div_lt_self Real.two_pi_pos hr1
  obtain ⟨w, hw_def⟩ : ∃ w : ℝ, w = ℓ / (16 * d) := ⟨_, rfl⟩
  have hw : 0 < w := by rw [hw_def]; exact div_pos hℓ0 (by positivity)
  have h4w : 4 * w = ℓ * (1 / (4 * d)) := by rw [hw_def]; field_simp; ring
  have hw4 : 4 * w < ℓ := by
    rw [h4w]
    have : 1 / (4 * (d:ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hℓd : ℓ ^ d = (2 * Real.pi) ^ d / S := by rw [hℓ_def, div_pow, hrd]
  have hSne : S ≠ 0 := by linarith
  have hSℓ : S * ℓ ^ d = (2 * Real.pi) ^ d := by rw [hℓd]; field_simp
  have hP : 0 < (2 * Real.pi) ^ d := by positivity
  -- the bump
  have hI : (2 * Real.pi) ^ d ≤ T4.bumpI θ w ℓ α d := by
    have h := T4.bumpI_ge hθs hθ0 hθ1 hθm hw hw4.le hℓ (d := d) (α := α) (by linarith)
    have hpow : (ℓ - 4 * w) ^ d = ℓ ^ d * q := by
      rw [show ℓ - 4 * w = ℓ * (1 - 1 / (4 * d)) by rw [h4w]; ring, mul_pow, hq_def]
    have : (α - 1) * (ℓ - 4 * w) ^ d = (2 * Real.pi) ^ d := by
      rw [hpow, ← hSℓ, hS_def]; ring
    linarith
  have hbump := T4.bump_pkg hθs hθ0 hθ1 hθm hw hw4.le hℓ (d := d) (α := α) (by linarith)
    hd0 (by linarith) hw4
  have hper : ∀ (x : Fin d → ℝ) (i : Fin d),
      T4.V0 θ w ℓ α d (x + Pi.single i (2 * Real.pi)) = T4.V0 θ w ℓ α d x := by
    intro x i
    simpa using T4.shift_periodic hθ0 hθ1 hw hw4.le hℓ (α := α) (0 : Fin d → ℝ) x i
  -- Gevrey condition
  have hL : 1 ≤ Real.log α := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hd1s : (d:ℝ) ≤ (d:ℝ) ^ (1 + s) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hd1 (by linarith : (1:ℝ) ≤ 1 + s)
  have hαr : r ≤ α ^ ((1:ℝ) / d) := by
    rw [hr_def]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have hLs : Real.log α ≤ Real.log α ^ s := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL (by linarith : (1:ℝ) ≤ s)
  have hprod : (d:ℝ) * r * Real.log α ≤
      (d : ℝ) ^ (1 + s) * α ^ ((1 : ℝ) / d) * Real.log α ^ s := by
    apply mul_le_mul (mul_le_mul hd1s hαr hr0.le (by positivity)) hLs (by linarith)
      (by positivity)
  have hY : 32 * A * B / Real.pi * ((d:ℝ) * r * Real.log α) ≤ 1 / ρ :=
    le_trans (mul_le_mul_of_nonneg_left hprod (by positivity)) hlow
  have hYρ := (le_div_iff₀ hρ).mp hY
  have hKw : 2 * A * B / w = 16 * A * B * d * r / Real.pi := by
    rw [hw_def, hℓ_def]; field_simp
  have hKρ : 2 * A * B / w * ρ * Real.log α ≤ 1 / 2 := by
    rw [hKw]
    have : 16 * A * B * d * r / Real.pi * ρ * Real.log α =
        (32 * A * B / Real.pi * ((d:ℝ) * r * Real.log α) * ρ) / 2 := by ring
    rw [this]; linarith
  have hPc : ∀ g : Fin d → ℝ,
      (fun x => T4.V0 θ w ℓ α d (x - g)) ∈ GibbsClass d s α (1 / 2) ρ := fun g =>
    T4.shift_mem_class hθs hθ0 hθ1 hθm hθd hw hw4.le hℓ (by linarith) s ρ hsm hρ hA hB hL hKρ g
  -- concentration
  obtain ⟨I, hI_def⟩ : ∃ I : ℝ, I = T4.bumpI θ w ℓ α d := ⟨_, rfl⟩
  rw [← hI_def] at hI hbump
  have hδ2 : 1 / 2 < (ℓ ^ d + I) / ((2 * Real.pi) ^ d + I) := by
    rw [lt_div_iff₀ (by linarith)]
    have : 0 < ℓ ^ d := pow_pos hℓ0 d
    linarith
  have hεδ : ε < (ℓ ^ d + I) / ((2 * Real.pi) ^ d + I) := by linarith
  have h3 := theorem_3 (T4.V0 θ w ℓ α d) hper (toTorus '' T4.box d ℓ) _ _ hbump
    (GibbsClass d s α (1 / 2) ρ) hPc k ε hεδ
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
  clear h3 hbump hPc hper hKρ hYρ hY hlow _hup hθd
  rw [T4.vol_box_img hℓ0 hℓ]
  have hδS : (1 + S) / 2 ≤ S * ((ℓ ^ d + I) / ((2 * Real.pi) ^ d + I)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith only [hP, hI])]
    rw [mul_add S (ℓ ^ d) I, hSℓ]
    have h := mul_nonneg (by linarith only [hS6] : (0:ℝ) ≤ S - 1) (sub_nonneg.mpr hI)
    linarith only [h]
  have hcalc : (2 * Real.pi) ^ d * ((ℓ ^ d + I) / ((2 * Real.pi) ^ d + I) - ε) /
      ℓ ^ d = S * ((ℓ ^ d + I) / ((2 * Real.pi) ^ d + I)) - S * ε := by
    rw [div_eq_iff (pow_pos hℓ0 d).ne']
    nth_rewrite 1 [← hSℓ]
    ring
  rw [hcalc]
  have hSε : S * ε ≤ S * ε₀ := mul_le_mul_of_nonneg_left hεε₀ (by linarith)
  have hSe : 3 / 4 * (α - 1) * (1 / 2 - ε₀) ≤ S * (1 / 2 - ε₀) :=
    mul_le_mul_of_nonneg_right hS34 he.le
  linarith only [hSe, hSε, hδS, hX]
