-- Prove2me | solution 1 for FiniteEnergyPlane.exists_rpow_bound_xiPart_ds_near_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T21:19:42.840095+00:00
-- url     : https://prove2.me/submissions/80b2b044-f977-4afb-9f72-fa0d9af8e445

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_ee.hex_b3.Thm_FiniteEnergyPlane_jtilde_id_sub_jtilde_zero_apply
import Theorems.hex_dc.hex_a5.Thm_FiniteEnergyPlane_jtilde_smul_of_pos
import Theorems.hex_57.hex_60.Thm_FiniteEnergyPlane_proj_smul_eq_of_mem_energySurface
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec
import Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.hex_e1.hex_3f.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x
import Theorems.hex_3e.hex_39.Thm_FiniteEnergyPlane_exists_norm_comp_le_of_comp_eq_zero
import Theorems.hex_2f.hex_90.Thm_FiniteEnergyPlane_norm_le_rpow_of_cylEndAt_bounds
import Theorems.hex_1c.hex_de.Thm_FiniteEnergyPlane_exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd
import Theorems.hex_c9.hex_27.Thm_FiniteEnergyPlane_proj_mem_energySurface

open FiniteEnergyPlane
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real
open scoped ContDiff Topology

/-! Algebra helpers for the tube coordinates (copied from Scratch/ZC_L0 `kta_*`). -/




set_option linter.unusedSimpArgs false

def kta_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

def kta_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

theorem kta_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((kta_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold kta_sig; split_ifs <;> rfl

theorem kta_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sig (kta_sig k) = k := by
  ext
  rw [kta_sig_val, kta_sig_val]
  split_ifs <;> omega

theorem kta_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sgn (kta_sig k) = - kta_sgn k := by
  unfold kta_sgn
  rw [kta_sig_val]
  split_ifs <;> (try norm_num) <;> omega

theorem kta_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sgn k * kta_sgn k = 1 := by
  unfold kta_sgn; split_ifs <;> norm_num

def kta_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm kta_sig kta_sig_sig

theorem kta_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : kta_sigE n k = kta_sig k := rfl

theorem kta_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = kta_sgn k * v (kta_sig k) := by
  unfold j0 kta_sgn kta_sig
  split_ifs <;> simp

theorem kta_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [kta_j0_apply, kta_j0_apply, kta_sig_sig, kta_sgn_sig]
  simp only [Pi.neg_apply]
  have := kta_sgn_sq k
  linear_combination (-(v k)) * this

theorem kta_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [kta_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem kta_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [kta_j0_apply, Pi.add_apply]; ring

theorem kta_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [kta_j0_apply, Pi.sub_apply]; ring

theorem kta_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem kta_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem kta_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [kta_dot_comm, kta_dot_smul_right, kta_dot_comm]

theorem kta_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem kta_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [kta_dot_comm, kta_dot_add_right, kta_dot_comm, kta_dot_comm u]

theorem kta_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem kta_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [kta_dot_comm, kta_dot_sub_right, kta_dot_comm, kta_dot_comm u]

theorem kta_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

theorem kta_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [kta_dot_comm, kta_dot_neg_right, kta_dot_comm]

theorem kta_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (kta_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [kta_sigE_apply, kta_j0_apply, kta_sig_sig, kta_sgn_sig]
  ring

theorem kta_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [kta_dot_j0_left, kta_j0_j0, kta_dot_neg_right, neg_neg]

theorem kta_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := kta_dot_j0_left u u
  rw [kta_dot_comm] at this
  linarith

theorem kta_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

theorem kta_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [kta_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem kta_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [kta_dot_j0_j0, kta_fderiv_eq_dot, kta_dot_comm]

theorem kta_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [kta_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [kta_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, kta_fderiv_eq_dot, kta_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [kta_j0_smul, kta_j0_j0, kta_dot_smul_left, kta_dot_neg_left,
      ← kta_fderiv_eq_dot, hw]; ring

theorem kta_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [kta_j0_add, kta_dot_add_left]
theorem kta_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [kta_dot_add_right]
theorem kta_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [kta_j0_sub, kta_dot_sub_left]
theorem kta_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [kta_dot_sub_right]
theorem kta_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [kta_j0_smul, kta_dot_smul_left]
theorem kta_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [kta_dot_smul_right]
theorem kta_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [kta_dot_j0_left, kta_dot_comm]
theorem kta_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := kta_om_anti u u; linarith

theorem kta_liouvilleCLM_apply {n : ℕ} (x v : V n) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

theorem kta_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem kta_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  have h1 := hu t ⟨ht, hHt⟩
  have h2 := hu (scaleToS H y) (kta_scale_spec H hH y hy)
  rw [h1, h2]



theorem kta_j0_contDiff {n : ℕ} : ContDiff ℝ ∞ (j0 : V n → V n) := by
  refine contDiff_pi.2 (fun k => ?_)
  have : (fun v : V n => j0 v k) = fun v => kta_sgn k * v (kta_sig k) := by
    funext v; exact kta_j0_apply v k
  rw [this]
  exact contDiff_const.mul (contDiff_apply ℝ ℝ (kta_sig k))

theorem kta_dH_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (m := ∞) (by simp)

theorem kta_grad_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (grad H) := by
  refine contDiff_pi.2 (fun k => ?_)
  exact (kta_dH_contDiff H hH).clm_apply contDiff_const

theorem kta_hamVF_contDiff {n : ℕ} (H : V n → ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (hamVF H) := kta_j0_contDiff.comp (kta_grad_contDiff H hH)

theorem kta_liouvilleCLM_contDiff {n : ℕ} : ContDiff ℝ ∞ (liouvilleCLM : V n → V n →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp kta_j0_contDiff).smul contDiff_const

theorem kta_reeb_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (kta_reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [kta_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact kta_liouvilleCLM_contDiff.clm_apply (kta_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (kta_hamVF_contDiff H hH.1).contDiffAt

theorem kta_scale_contDiffAt {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y₀ : V n)
    (hy₀ : y₀ ≠ 0) : ContDiffAt ℝ ∞ (scaleToS H) y₀ := by
  obtain ⟨hr, hHx⟩ := kta_scale_spec H hH y₀ hy₀
  set r := scaleToS H y₀
  set f : V n × ℝ → ℝ := fun p => H (p.2 • p.1) with hf
  have hfc : ContDiff ℝ ∞ f := hH.1.comp (ContDiff.smul contDiff_snd contDiff_fst)
  set u : V n × ℝ := (y₀, r)
  have cdf : ContDiffAt ℝ ∞ f u := hfc.contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- derivative
  have hg : HasFDerivAt (fun p : V n × ℝ => p.2 • p.1)
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀) u := by
    have h1 : HasFDerivAt (fun p : V n × ℝ => p.2) (ContinuousLinearMap.snd ℝ (V n) ℝ) u :=
      hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : V n × ℝ => p.1) (ContinuousLinearMap.fst ℝ (V n) ℝ) u :=
      hasFDerivAt_fst
    exact h1.smul h2
  have hHd : HasFDerivAt H (fderiv ℝ H (r • y₀)) (r • y₀) :=
    (hH.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hfd : HasFDerivAt f ((fderiv ℝ H (r • y₀)).comp
      (r • ContinuousLinearMap.fst ℝ (V n) ℝ + (ContinuousLinearMap.snd ℝ (V n) ℝ).smulRight y₀)) u :=
    hHd.comp u hg
  have hpos : 0 < fderiv ℝ H (r • y₀) y₀ := by
    have := hH.2.2 (r • y₀) hHx
    rw [map_smul, smul_eq_mul] at this
    exact pos_of_mul_pos_right this hr.le
  set c := fderiv ℝ H (r • y₀) y₀
  have hL1 : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ) 1 = c := by
    rw [hfd.fderiv]; simp [c]
  have if₂ : (fderiv ℝ f u ∘L .inr ℝ (V n) ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := c⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      rw [show c⁻¹ = c⁻¹ • (1:ℝ) by simp, map_smul, hL1, smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · apply ContinuousLinearMap.ext_ring
      rw [ContinuousLinearMap.comp_apply, hL1]
      simp [inv_mul_cancel₀ hpos.ne']
  set ψ := ContDiffAt.implicitFunction cdf pn if₂
  have hψc : ContDiffAt ℝ ∞ ψ y₀ := ContDiffAt.contDiffAt_implicitFunction cdf pn if₂
  have hψ0 : ψ y₀ = r := ContDiffAt.implicitFunction_apply_self cdf pn if₂
  have hψeq := ContDiffAt.eventually_apply_implicitFunction cdf pn if₂
  have hψpos : ∀ᶠ y in 𝓝 y₀, 0 < ψ y := by
    have := hψc.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < ψ y₀ by rw [hψ0]; exact hr))
    exact this
  have hne : ∀ᶠ y in 𝓝 y₀, y ≠ 0 := isOpen_ne.mem_nhds hy₀
  have hev : ψ =ᶠ[𝓝 y₀] scaleToS H := by
    filter_upwards [hψeq, hψpos, hne] with y h1 h2 h3
    have h1' : H (ψ y • y) = 1 := by
      have : f (y, ψ y) = f u := h1
      simp only [hf, u] at this
      rw [this, hHx]
    exact (kta_scale_unique H hH y h3 (ψ y) h2 h1').symm
  exact hψc.congr_of_eventuallyEq hev.symm

namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff Real

noncomputable section

namespace DCYL

variable {n : ℕ}

/-- The contact-plane projection `W(y) = J̃_id(y) - J̃_0(y)`. -/
def xiW (H : V n → ℝ) (y : V n) : V n →L[ℝ] V n :=
  Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y

lemma ne_zero_of_mem {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : x ∈ energySurface H) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx
  simp at this

lemma xiW_apply_of_mem {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : x ∈ energySurface H) (v : V n) :
    xiW H x v = v - (fderiv ℝ H x v / fderiv ℝ H x x) • x - liouville x v • reeb H x := by
  have hp : proj H x = x := by
    have := proj_smul_eq_of_mem_energySurface H hH x hx 1 one_pos
    rwa [one_smul] at this
  unfold xiW
  rw [jtilde_id_sub_jtilde_zero_apply, hp]

lemma xiW_self {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : x ∈ energySurface H) : xiW H x x = 0 := by
  rw [xiW_apply_of_mem hH hx, div_self (hH.2.2 x hx).ne']
  have : liouville x x = 0 := by unfold liouville; rw [kta_om_self]; simp
  rw [this]; simp

lemma xiW_reeb {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V n}
    (hx : x ∈ energySurface H) : xiW H x (reeb H x) = 0 := by
  obtain ⟨-, h1, h2, -⟩ := reeb_spec H hH x hx
  rw [xiW_apply_of_mem hH hx, h1, h2]; simp

lemma xiW_smul {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (y : V n) {c : ℝ}
    (hc : 0 < c) : xiW H (c • y) = xiW H y := by
  unfold xiW
  rw [jtilde_smul_of_pos H hH _ y hc, jtilde_smul_of_pos H hH _ y hc]

lemma contDiffOn_xiW {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) :
    ContDiffOn ℝ ∞ (fun p : V n × V n => xiW H p.1 p.2) {p | p.1 ≠ 0} := by
  have h1 := contDiffOn_jtilde_of_contDiff H hH (fun _ => ContinuousLinearMap.id ℝ (V n))
    contDiff_const
  have h2 := contDiffOn_jtilde_of_contDiff H hH (fun _ => (0 : V n →L[ℝ] V n)) contDiff_const
  have h3 : ContDiffOn ℝ ∞ (xiW H) {y | y ≠ 0} := h1.sub h2
  have h4 : ContDiffOn ℝ ∞ (fun p : V n × V n => xiW H p.1) {p | p.1 ≠ 0} :=
    h3.comp contDiff_fst.contDiffOn (fun p hp => hp)
  exact h4.clm_apply contDiff_snd.contDiffOn

lemma isOpen_fst_ne : IsOpen {p : V n × V n | p.1 ≠ 0} :=
  isOpen_ne_fun continuous_fst continuous_const

lemma reeb_eq_deriv {H : V n → ℝ} (Q : ReebOrbit H) (τ : ℝ) :
    deriv Q.x τ = reeb H (Q.x τ) := (Q.hasDerivAt τ).deriv

lemma contDiff_deriv_x {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H) :
    ContDiff ℝ ∞ (deriv Q.x) := (contDiff_infty_iff_deriv.1 (ReebOrbit.contDiff_x H hH Q)).2

lemma periodic_x {H : V n → ℝ} (Q : ReebOrbit H) : Function.Periodic Q.x Q.T := Q.periodic

lemma periodic_deriv_x {H : V n → ℝ} (Q : ReebOrbit H) : Function.Periodic (deriv Q.x) Q.T := by
  intro τ
  rw [reeb_eq_deriv, reeb_eq_deriv, Q.periodic]

/-- The orbit stays away from `0`. -/
lemma exists_pos_le_norm_x {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H) :
    ∃ m > (0 : ℝ), ∀ τ, m ≤ ‖Q.x τ‖ := by
  have hc : IsCompact (range Q.x) := (periodic_x Q).compact_of_continuous Q.T_pos.ne'
    (ReebOrbit.contDiff_x H hH Q).continuous
  obtain ⟨y, ⟨τ₀, rfl⟩, hmin⟩ := hc.exists_isMinOn (range_nonempty _) continuous_norm.continuousOn
  refine ⟨‖Q.x τ₀‖, norm_pos_iff.2 (ne_zero_of_mem hH (Q.mem τ₀)), fun τ => ?_⟩
  exact hmin ⟨τ, rfl⟩

/-- The jet curve `g κ τ = (x τ, κ • x'(τ))`. -/
def g {H : V n → ℝ} (Q : ReebOrbit H) (κ : ℝ) (τ : ℝ) : V n × V n := (Q.x τ, κ • deriv Q.x τ)

lemma contDiff_g {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H) (κ : ℝ) :
    ContDiff ℝ ∞ (g Q κ) :=
  (ReebOrbit.contDiff_x H hH Q).prodMk ((contDiff_deriv_x hH Q).const_smul κ)

lemma periodic_g {H : V n → ℝ} (Q : ReebOrbit H) (κ : ℝ) : Function.Periodic (g Q κ) Q.T := by
  intro τ; simp only [g]; rw [Q.periodic, periodic_deriv_x Q τ]

lemma isCompact_range_g {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H)
    (κ : ℝ) : IsCompact (range (g Q κ)) :=
  (periodic_g Q κ).compact_of_continuous Q.T_pos.ne' (contDiff_g hH Q κ).continuous

lemma range_g_subset {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H)
    (κ : ℝ) : range (g Q κ) ⊆ {p : V n × V n | p.1 ≠ 0} := by
  rintro _ ⟨τ, rfl⟩
  exact ne_zero_of_mem hH (Q.mem τ)

lemma xiW_g {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H) (κ τ : ℝ) :
    xiW H (g Q κ τ).1 (g Q κ τ).2 = 0 := by
  simp only [g]
  rw [map_smul, reeb_eq_deriv, xiW_reeb hH (Q.mem τ), smul_zero]

lemma exists_bound_deriv_g {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H)
    (κ : ℝ) : ∃ B, ∀ τ, ‖deriv (g Q κ) τ‖ ≤ B := by
  have hp : Function.Periodic (deriv (g Q κ)) Q.T := by
    intro τ
    have h := periodic_g Q κ
    have hf : (fun x => g Q κ (x + Q.T)) = g Q κ := funext h
    calc deriv (g Q κ) (τ + Q.T) = deriv (fun x => g Q κ (x + Q.T)) τ :=
          (deriv_comp_add_const (f := g Q κ) (a := Q.T) (x := τ)).symm
      _ = deriv (g Q κ) τ := by rw [hf]
  have hb := hp.isBounded_of_continuous Q.T_pos.ne'
    ((contDiff_g hH Q κ).continuous_deriv (by simp))
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  exact ⟨B, fun τ => hB _ ⟨τ, rfl⟩⟩

end DCYL

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff Real

noncomputable section

namespace DCYL

variable {n : ℕ}

lemma hasFDerivAt_orbit {H : V n → ℝ} (Q : ReebOrbit H) (a c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => Q.x (a * q.2 + c))
      ((a • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv Q.x (a * p.2 + c))) p := by
  have hl : HasFDerivAt (fun q : ℝ × ℝ => a * q.2 + c) (a • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul a).add_const c
    simpa using this
  have hx : HasDerivAt Q.x (deriv Q.x (a * p.2 + c)) (a * p.2 + c) := by
    rw [reeb_eq_deriv]; exact Q.hasDerivAt _
  refine (hx.hasFDerivAt.comp p hl).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun h => by simp [smul_smul]

lemma hasFDerivAt_g_comp {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H)
    (κ a c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => g Q κ (a * q.2 + c))
      ((a • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (g Q κ) (a * p.2 + c))) p := by
  have hl : HasFDerivAt (fun q : ℝ × ℝ => a * q.2 + c) (a • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul a).add_const c
    simpa using this
  have hx : HasDerivAt (g Q κ) (deriv (g Q κ) (a * p.2 + c)) (a * p.2 + c) :=
    ((contDiff_g hH Q κ).differentiable (by simp) _).hasDerivAt
  refine (hx.hasFDerivAt.comp p hl).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun h => by simp [smul_smul]

theorem jet_decay {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (Q : ReebOrbit H)
    (ε c b : ℝ) (hb : 0 < b) (m₀ : ℝ) (hm : 0 < m₀) (hm₀ : ∀ τ, m₀ ≤ ‖Q.x τ‖)
    (Wf : ℝ × ℝ → V n) (sW : ℝ)
    (hWsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Wf p - Q.x (ε * Q.T * p.2 + c)) (Ioi sW ×ˢ univ))
    (hWb : ∀ m : ℕ, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => Wf p - Q.x (ε * Q.T * p.2 + c)) (s, t)‖ ≤
        C * Real.exp (-(b * s)))
    (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
    ∃ S C : ℝ, ∀ s ≥ S, ∀ t : ℝ,
      ContDiffAt ℝ ∞ Wf (s, t) ∧ m₀ / 2 ≤ ‖Wf (s, t)‖ ∧
      DifferentiableAt ℝ (fun q => xiW H (Wf q) (fderiv ℝ Wf q v)) (s, t) ∧
      ‖xiW H (Wf (s, t)) (fderiv ℝ Wf (s, t) v)‖ ≤ C * Real.exp (-(b * s)) ∧
      ‖fderiv ℝ (fun q => xiW H (Wf q) (fderiv ℝ Wf q v)) (s, t)‖ ≤
        C * Real.exp (-(b * s)) := by
  set X : ℝ × ℝ → V n := fun p => Q.x (ε * Q.T * p.2 + c) with hXdef
  set Y : ℝ × ℝ → V n := fun p => Wf p - X p with hYdef
  set κ : ℝ := ε * Q.T * v.2 with hκ
  have hX : ContDiff ℝ ∞ X :=
    (ReebOrbit.contDiff_x H hH Q).comp ((contDiff_const.mul contDiff_snd).add contDiff_const)
  obtain ⟨C0, s0, h0b⟩ := hWb 0
  obtain ⟨C1, s1, h1b⟩ := hWb 1
  obtain ⟨C2, s2, h2b⟩ := hWb 2
  set K₀ : ℝ := |C0| + |C1| + |C2| + 1 with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  set S' : ℝ := max (max sW s0) (max s1 s2) with hS'
  set Uo : Set (ℝ × ℝ) := Ioi S' ×ˢ univ with hUo
  have hUoo : IsOpen Uo := isOpen_Ioi.prod isOpen_univ
  have hmemW : ∀ p ∈ Uo, p ∈ Ioi sW ×ˢ (univ : Set ℝ) := fun p hp =>
    ⟨show sW < p.1 from lt_of_le_of_lt (le_trans (le_max_left sW s0) (le_max_left _ _)) hp.1,
      trivial⟩
  have hge : ∀ p ∈ Uo, s0 ≤ p.1 ∧ s1 ≤ p.1 ∧ s2 ≤ p.1 := by
    intro p hp
    have h := (show S' < p.1 from hp.1)
    refine ⟨?_, ?_, ?_⟩
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans h.le
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans h.le
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans h.le
  have hWsm' : ContDiffOn ℝ ∞ Wf (Ioi sW ×ˢ univ) :=
    (hWsm.add hX.contDiffOn).congr (fun p _ => (sub_add_cancel (Wf p) (X p)).symm)
  have hYsm : ContDiffOn ℝ ∞ Y (Ioi sW ×ˢ univ) := hWsm
  have hWat : ∀ p ∈ Uo, ContDiffAt ℝ ∞ Wf p := fun p hp =>
    hWsm'.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (hmemW p hp))
  have hYat : ∀ p ∈ Uo, ContDiffAt ℝ ∞ Y p := fun p hp =>
    hYsm.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (hmemW p hp))
  -- the jets
  set f : ℝ × ℝ → V n × V n := fun p => (Wf p, fderiv ℝ Wf p v) with hf
  set f₀ : ℝ × ℝ → V n × V n := fun p => g Q κ (ε * Q.T * p.2 + c) with hf₀
  have hDX : ∀ p, fderiv ℝ X p v = κ • deriv Q.x (ε * Q.T * p.2 + c) := by
    intro p
    rw [(hasFDerivAt_orbit Q (ε * Q.T) c p).fderiv]
    simp [hκ, smul_smul]
  have hf₀eq : ∀ p, f₀ p = (X p, fderiv ℝ X p v) := by
    intro p; rw [hDX]; rfl
  have hDWd : ∀ p ∈ Uo, DifferentiableAt ℝ (fun q => fderiv ℝ Wf q v) p := fun p hp =>
    (((hWat p hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hDYd : ∀ p ∈ Uo, DifferentiableAt ℝ (fderiv ℝ Y) p := fun p hp =>
    ((hYat p hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hfd : DifferentiableOn ℝ f Uo := fun p hp =>
    (((hWat p hp).differentiableAt (by simp)).prodMk (hDWd p hp)).differentiableWithinAt
  have hf₀d : DifferentiableOn ℝ f₀ Uo := fun p _ =>
    (hasFDerivAt_g_comp hH Q κ (ε * Q.T) c p).differentiableAt.differentiableWithinAt
  -- the derivative of `f₀` is bounded
  obtain ⟨B, hB⟩ := exists_bound_deriv_g hH Q κ
  have hM : ∀ p ∈ Uo, ‖fderiv ℝ f₀ p‖ ≤ |ε * Q.T| * max B 0 := by
    intro p _
    rw [(hasFDerivAt_g_comp hH Q κ (ε * Q.T) c p).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have key : ((ε * Q.T) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (deriv (g Q κ) (ε * Q.T * p.2 + c)) h =
        (ε * Q.T * h.2) • deriv (g Q κ) (ε * Q.T * p.2 + c) := by simp
    rw [key, norm_smul, Real.norm_eq_abs, abs_mul]
    have := hB (ε * Q.T * p.2 + c)
    have h2 : |h.2| ≤ ‖h‖ := by have := norm_snd_le h; rwa [Real.norm_eq_abs] at this
    calc |ε * Q.T| * |h.2| * ‖deriv (g Q κ) (ε * Q.T * p.2 + c)‖
        ≤ |ε * Q.T| * ‖h‖ * max B 0 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
            (this.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ = |ε * Q.T| * max B 0 * ‖h‖ := by ring
  -- closeness
  have hdiff : ∀ p ∈ Uo, f p - f₀ p = (Y p, fderiv ℝ Y p v) := by
    intro p hp
    rw [hf₀eq]
    have hXd : DifferentiableAt ℝ X p := hX.differentiable (by simp) p
    have hWd : DifferentiableAt ℝ Wf p := (hWat p hp).differentiableAt (by simp)
    have : fderiv ℝ Y p = fderiv ℝ Wf p - fderiv ℝ X p := fderiv_sub hWd hXd
    simp only [hf, Prod.mk_sub_mk, this, ContinuousLinearMap.sub_apply]
    rfl
  set εf : ℝ × ℝ → ℝ := fun p => K₀ * Real.exp (-(b * p.1)) with hεf
  have hY0 : ∀ p ∈ Uo, ‖Y p‖ ≤ |C0| * Real.exp (-(b * p.1)) := by
    intro p hp
    have := h0b p.1 (hge p hp).1 p.2
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hY1 : ∀ p ∈ Uo, ‖fderiv ℝ Y p‖ ≤ |C1| * Real.exp (-(b * p.1)) := by
    intro p hp
    have := h1b p.1 (hge p hp).2.1 p.2
    rw [norm_iteratedFDeriv_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hY2 : ∀ p ∈ Uo, ‖fderiv ℝ (fderiv ℝ Y) p‖ ≤ |C2| * Real.exp (-(b * p.1)) := by
    intro p hp
    have := h2b p.1 (hge p hp).2.2 p.2
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have he : ∀ p : ℝ × ℝ, 0 < Real.exp (-(b * p.1)) := fun p => Real.exp_pos _
  have hDYv : ∀ p ∈ Uo, ‖fderiv ℝ Y p v‖ ≤ ‖fderiv ℝ Y p‖ := by
    intro p _
    calc ‖fderiv ℝ Y p v‖ ≤ ‖fderiv ℝ Y p‖ * ‖v‖ := (fderiv ℝ Y p).le_opNorm v
      _ ≤ ‖fderiv ℝ Y p‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = ‖fderiv ℝ Y p‖ := mul_one _
  have h0 : ∀ p ∈ Uo, ‖f p - f₀ p‖ ≤ εf p := by
    intro p hp
    rw [hdiff p hp, Prod.norm_def]
    have a1 := hY0 p hp
    have a2 := (hDYv p hp).trans (hY1 p hp)
    have hep := he p
    refine max_le (a1.trans ?_) (a2.trans ?_)
    · apply mul_le_mul_of_nonneg_right _ hep.le
      have := abs_nonneg C1; have := abs_nonneg C2; linarith
    · apply mul_le_mul_of_nonneg_right _ hep.le
      have := abs_nonneg C0; have := abs_nonneg C2; linarith
  have h1 : ∀ p ∈ Uo, ‖fderiv ℝ f p - fderiv ℝ f₀ p‖ ≤ εf p := by
    intro p hp
    have hev : (fun q => f q - f₀ q) =ᶠ[𝓝 p] fun q => (Y q, fderiv ℝ Y q v) :=
      Filter.eventually_of_mem (hUoo.mem_nhds hp) fun q hq => hdiff q hq
    have hsub : fderiv ℝ f p - fderiv ℝ f₀ p = fderiv ℝ (fun q => f q - f₀ q) p :=
      (fderiv_sub ((hfd p hp).differentiableAt (hUoo.mem_nhds hp))
        ((hf₀d p hp).differentiableAt (hUoo.mem_nhds hp))).symm
    have hYd : DifferentiableAt ℝ Y p := (hYat p hp).differentiableAt (by simp)
    have hH2 := hYd.hasFDerivAt.prodMk ((hDYd p hp).hasFDerivAt.clm_apply (hasFDerivAt_const v p))
    rw [hsub, hev.fderiv_eq, hH2.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    have hep := he p
    refine max_le ((hY1 p hp).trans ?_) ?_
    · apply mul_le_mul_of_nonneg_right _ hep.le
      have := abs_nonneg C0; have := abs_nonneg C2; linarith
    · simp only [ContinuousLinearMap.comp_zero, zero_add]
      calc ‖(fderiv ℝ (fderiv ℝ Y) p).flip v‖ ≤ ‖(fderiv ℝ (fderiv ℝ Y) p).flip‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ (fderiv ℝ Y) p‖ * 1 := by
            rw [ContinuousLinearMap.opNorm_flip]
            exact mul_le_mul_of_nonneg_left hv (by positivity)
        _ ≤ |C2| * Real.exp (-(b * p.1)) := by rw [mul_one]; exact hY2 p hp
        _ ≤ εf p := by
            apply mul_le_mul_of_nonneg_right _ hep.le
            have := abs_nonneg C0; have := abs_nonneg C1; linarith
  -- apply the general estimate
  obtain ⟨η, hη, C', hC'⟩ := exists_norm_comp_le_of_comp_eq_zero
    (fun p : V n × V n => xiW H p.1 p.2) {p | p.1 ≠ 0} isOpen_fst_ne
    ((contDiffOn_xiW hH).of_le (WithTop.coe_le_coe.2 le_top))
    (range (g Q κ)) (isCompact_range_g hH Q κ) (range_g_subset hH Q κ)
    Uo hUoo f f₀ hfd hf₀d (fun p _ => ⟨_, rfl⟩) (fun p _ => xiW_g hH Q κ _)
    _ hM εf h0 h1
  -- thresholds
  set η' : ℝ := min η (m₀ / 2) with hη'
  have hη'pos : 0 < η' := lt_min hη (by linarith)
  set S₃ : ℝ := Real.log (K₀ / η') / b with hS₃
  refine ⟨max (S' + 1) (S₃ + 1), C' * K₀, fun s hs t => ?_⟩
  have hs1 : S' + 1 ≤ s := (le_max_left _ _).trans hs
  have hs3 : S₃ + 1 ≤ s := (le_max_right _ _).trans hs
  have hpU : (s, t) ∈ Uo := ⟨show S' < s by linarith, trivial⟩
  have hεlt : εf (s, t) < η' := by
    show K₀ * Real.exp (-(b * s)) < η'
    rw [← lt_div_iff₀' hK₀pos, ← Real.lt_log_iff_exp_lt (by positivity)]
    have : Real.log (K₀ / η') < b * s := by
      rw [hS₃] at hs3
      have := (div_lt_iff₀ hb).1 (show Real.log (K₀ / η') / b < s by linarith)
      linarith
    rw [Real.log_div hη'pos.ne' hK₀pos.ne'] at *
    rw [Real.log_div hK₀pos.ne' hη'pos.ne'] at this
    linarith
  obtain ⟨hv1, hv2⟩ := hC' (s, t) hpU (hεlt.trans_le (min_le_left _ _))
  have hlow : m₀ / 2 ≤ ‖Wf (s, t)‖ := by
    have hYs := hY0 _ hpU
    have hXs : m₀ ≤ ‖X (s, t)‖ := hm₀ _
    have hεm : εf (s, t) < m₀ / 2 := hεlt.trans_le (min_le_right _ _)
    have hYε : ‖Y (s, t)‖ ≤ εf (s, t) := by
      refine hYs.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have := abs_nonneg C1; have := abs_nonneg C2; linarith
    have htri : ‖X (s, t)‖ ≤ ‖Wf (s, t)‖ + ‖Y (s, t)‖ := by
      have : X (s, t) = Wf (s, t) - Y (s, t) := by simp [Y]
      rw [this]; exact norm_sub_le _ _
    linarith
  have hW0 : Wf (s, t) ≠ 0 := by
    intro h; rw [h, norm_zero] at hlow; linarith
  refine ⟨hWat _ hpU, hlow, ?_, ?_, ?_⟩
  · have hΨ : DifferentiableAt ℝ (fun p : V n × V n => xiW H p.1 p.2) (f (s, t)) :=
      ((contDiffOn_xiW hH).contDiffAt (isOpen_fst_ne.mem_nhds hW0)).differentiableAt (by simp)
    exact hΨ.comp (s, t) ((hfd _ hpU).differentiableAt (hUoo.mem_nhds hpU))
  · simpa [εf, mul_assoc] using hv1
  · simpa [εf, mul_assoc] using hv2

end DCYL

end

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Set Metric Filter Topology
open scoped ContDiff Real

noncomputable section

namespace DCYL

variable {n : ℕ}

lemma exp_two_aCoord_smul_proj (H : V n → ℝ) (y : V n) :
    Real.exp (2 * aCoord H y) • proj H y = y := by
  have hr : 0 < scaleToS H y := by
    unfold scaleToS; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact one_pos
  simp only [aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma norm_cylEndAt_sub (z : ℂ) (q : ℝ × ℝ) :
    ‖cylEndAt z q.1 q.2 - z‖ = Real.exp (-(2 * π * q.1)) := by
  simp only [cylEndAt, cwLoop, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_exp]; simp

/-- The cylinder estimate for one direction `v`. -/
theorem cyl_decay {H : V n → ℝ} (hH : IsStrictlyStarShapedLevel H) (u : ℂ → V n) (z : ℂ)
    (r : ℝ) (hr : 0 < r) (hune : ∀ ζ ∈ ball z r \ {z}, u ζ ≠ 0)
    (Q : ReebOrbit H) (ε c d b : ℝ) (hb : 0 < b) (m₀ : ℝ) (hm : 0 < m₀)
    (hm₀ : ∀ τ, m₀ ≤ ‖Q.x τ‖)
    (sA : ℝ) (hAsm : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => endA H u (cylEndAt z) p - ε * Q.T * p.1 - d) (Ioi sA ×ˢ univ))
    (hAb : ∀ m : ℕ, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => endA H u (cylEndAt z) p - ε * Q.T * p.1 - d)
        (s, t)‖ ≤ C * Real.exp (-(b * s)))
    (sW : ℝ) (hWsm : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => endW H u (cylEndAt z) p - Q.x (ε * Q.T * p.2 + c)) (Ioi sW ×ˢ univ))
    (hWb : ∀ m : ℕ, ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∀ t : ℝ,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × ℝ => endW H u (cylEndAt z) p - Q.x (ε * Q.T * p.2 + c))
        (s, t)‖ ≤ C * Real.exp (-(b * s)))
    (v : ℝ × ℝ) (hv : ‖v‖ ≤ 1) :
    ∃ S C : ℝ, ∀ s ≥ S, ∀ t : ℝ,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => xiW H (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t) ∧
      ‖xiW H (u (cylEndAt z s t))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) (s, t) v)‖ ≤
          C * ‖u (cylEndAt z s t)‖ * Real.exp (-(b * s)) ∧
      ‖fderiv ℝ (fun q : ℝ × ℝ => xiW H (u (cylEndAt z q.1 q.2))
        (fderiv ℝ (fun q' : ℝ × ℝ => u (cylEndAt z q'.1 q'.2)) q v)) (s, t)‖ ≤
          C * ‖u (cylEndAt z s t)‖ * Real.exp (-(b * s)) := by
  set U : ℝ × ℝ → V n := fun q => u (cylEndAt z q.1 q.2) with hUdef
  set Wf : ℝ × ℝ → V n := fun p => endW H u (cylEndAt z) p with hWfdef
  set A : ℝ × ℝ → ℝ := fun p => endA H u (cylEndAt z) p with hAdef
  set Ya : ℝ × ℝ → ℝ := fun p => A p - ε * Q.T * p.1 - d with hYadef
  have hUeq : U = fun q => Real.exp (2 * A q) • Wf q :=
    funext fun q => (exp_two_aCoord_smul_proj H (U q)).symm
  obtain ⟨S1, C1, hJ⟩ := jet_decay hH Q ε c b hb m₀ hm hm₀ Wf sW hWsm hWb v hv
  obtain ⟨CA, sA1, hA1⟩ := hAb 1
  set MA : ℝ := |CA| + |ε * Q.T| with hMA
  have hX : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Q.x (ε * Q.T * p.2 + c)) :=
    (ReebOrbit.contDiff_x H hH Q).comp ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hWsm' : ContDiffOn ℝ ∞ Wf (Ioi sW ×ˢ univ) :=
    (hWsm.add hX.contDiffOn).congr (fun p _ => (sub_add_cancel (Wf p) _).symm)
  set S₀ : ℝ := -Real.log r / (2 * π) with hS₀
  set S' : ℝ := max (max sA sW) (max S₀ 0) with hS'
  set Uo : Set (ℝ × ℝ) := Ioi S' ×ˢ univ with hUo
  have hUoo : IsOpen Uo := isOpen_Ioi.prod isOpen_univ
  have hpi := Real.pi_pos
  have hUo_mem : ∀ q ∈ Uo, sA < q.1 ∧ sW < q.1 ∧ S₀ < q.1 ∧ 0 < q.1 := by
    intro q hq
    have h : S' < q.1 := hq.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) h
    · exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) h
    · exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) h
    · exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) h
  have hcyl_mem : ∀ q ∈ Uo, cylEndAt z q.1 q.2 ∈ ball z r \ {z} := by
    intro q hq
    have hq0 := (hUo_mem q hq).2.2.1
    have hn : ‖cylEndAt z q.1 q.2 - z‖ = Real.exp (-(2 * π * q.1)) := norm_cylEndAt_sub z q
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hn]
      have : -(2 * π * q.1) < Real.log r := by
        rw [hS₀, div_lt_iff₀ (by positivity)] at hq0
        linarith
      calc Real.exp (-(2 * π * q.1)) < Real.exp (Real.log r) := Real.exp_lt_exp.2 this
        _ = r := Real.exp_log hr
    · intro h
      rw [mem_singleton_iff] at h
      rw [h, sub_self, norm_zero] at hn
      exact (Real.exp_pos _).ne hn
  have hWS : ∀ q ∈ Uo, Wf q ∈ energySurface H := fun q hq =>
    proj_mem_energySurface H hH _ (hune _ (hcyl_mem q hq))
  have hWd : ∀ q ∈ Uo, DifferentiableAt ℝ Wf q := fun q hq =>
    (hWsm'.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨(hUo_mem q hq).2.1, trivial⟩)).differentiableAt (by simp)
  have hYad : ∀ q ∈ Uo, DifferentiableAt ℝ Ya q := fun q hq =>
    (hAsm.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨(hUo_mem q hq).1, trivial⟩)).differentiableAt (by simp)
  have hAeq : A = fun q => Ya q + (ε * Q.T * q.1 + d) := funext fun q => by simp [Ya]
  have hAhas : ∀ q ∈ Uo, HasFDerivAt A
      (fderiv ℝ Ya q + (ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
    intro q hq
    rw [hAeq]
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => ε * Q.T * q.1 + d)
        ((ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
      have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_smul (ε * Q.T)).add_const d
      simpa using this
    exact (hYad q hq).hasFDerivAt.add h2
  -- the key identity
  set Φ : ℝ × ℝ → V n := fun q => xiW H (Wf q) (fderiv ℝ Wf q v) with hΦ
  set Ξ : ℝ × ℝ → V n := fun q => xiW H (u (cylEndAt z q.1 q.2)) (fderiv ℝ U q v) with hΞ
  have hid : ∀ q ∈ Uo, Ξ q = Real.exp (2 * A q) • Φ q := by
    intro q hq
    have hAd : DifferentiableAt ℝ (fun q => Real.exp (2 * A q)) q :=
      ((hAhas q hq).differentiableAt.const_mul 2).exp
    have hD : fderiv ℝ U q v = (fderiv ℝ (fun q => Real.exp (2 * A q)) q v) • Wf q +
        Real.exp (2 * A q) • fderiv ℝ Wf q v := by
      have hh : HasFDerivAt (fun q => Real.exp (2 * A q) • Wf q)
          (Real.exp (2 * A q) • fderiv ℝ Wf q +
            (fderiv ℝ (fun q => Real.exp (2 * A q)) q).smulRight (Wf q)) q :=
        hAd.hasFDerivAt.smul (hWd q hq).hasFDerivAt
      rw [hUeq, hh.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply]
      abel
    have hU : u (cylEndAt z q.1 q.2) = Real.exp (2 * A q) • Wf q := congrFun hUeq q
    simp only [hΞ, hΦ]
    rw [hD, hU, xiW_smul hH _ (Real.exp_pos _), map_add, map_smul, map_smul,
      xiW_self hH (hWS q hq), smul_zero, zero_add]
  set C' : ℝ := max C1 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hMA0 : 0 ≤ MA := by positivity
  refine ⟨max S1 (max (S' + 1) sA1), (2 / m₀) * C' * (1 + 2 * MA), fun s hs t => ?_⟩
  have hsS1 : S1 ≤ s := (le_max_left _ _).trans hs
  have hsS' : S' + 1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hsA1 : sA1 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  set p : ℝ × ℝ := (s, t) with hp
  have hpU : p ∈ Uo := ⟨show S' < s by linarith, trivial⟩
  obtain ⟨-, hlow, hΦd, hΦb, hΦD⟩ := hJ s hsS1 t
  have hs0 : 0 < s := (hUo_mem p hpU).2.2.2
  set e : ℝ := Real.exp (-(b * s)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]; nlinarith
  -- derivative of the weight
  have hAexp : HasFDerivAt (fun q => Real.exp (2 * A q))
      (Real.exp (2 * A p) • ((2 : ℝ) • (fderiv ℝ Ya p + (ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ))) p :=
    ((hAhas p hpU).const_mul 2).exp
  have hDA : ‖fderiv ℝ Ya p + (ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ MA := by
    have h1 := hA1 s hsA1 t
    rw [norm_iteratedFDeriv_one] at h1
    have h2 : ‖(ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ |ε * Q.T| := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ε * Q.T| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ |ε * Q.T| * 1 :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le _ _ _) (abs_nonneg _)
        _ = |ε * Q.T| := mul_one _
    have h3 : CA * e ≤ |CA| := by
      calc CA * e ≤ |CA| * e := mul_le_mul_of_nonneg_right (le_abs_self _) he0.le
        _ ≤ |CA| * 1 := mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
        _ = |CA| := mul_one _
    calc _ ≤ ‖fderiv ℝ Ya p‖ + ‖(ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ |CA| + |ε * Q.T| := add_le_add (h1.trans h3) h2
  have hDexp : ‖Real.exp (2 * A p) • ((2 : ℝ) • (fderiv ℝ Ya p +
      (ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ))‖ ≤ Real.exp (2 * A p) * (2 * MA) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDA (by norm_num))
      (Real.exp_pos _).le
  -- the weight is controlled by `‖u‖`
  have hUp : u (cylEndAt z s t) = Real.exp (2 * A p) • Wf p := congrFun hUeq p
  have hweight : Real.exp (2 * A p) ≤ (2 / m₀) * ‖u (cylEndAt z s t)‖ := by
    rw [hUp, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hx := Real.exp_pos (2 * A p)
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith
  have hΦb' : ‖Φ p‖ ≤ C' * e := hΦb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he0.le)
  have hΦD' : ‖fderiv ℝ Φ p‖ ≤ C' * e :=
    hΦD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he0.le)
  have hev : Ξ =ᶠ[𝓝 p] fun q => Real.exp (2 * A q) • Φ q :=
    Filter.eventually_of_mem (hUoo.mem_nhds hpU) fun q hq => hid q hq
  have hh2 := (hAexp.smul hΦd.hasFDerivAt).congr_of_eventuallyEq hev
  have hU0 : 0 ≤ ‖u (cylEndAt z s t)‖ := norm_nonneg _
  have hfin : Real.exp (2 * A p) * (C' * e) * (1 + 2 * MA) ≤
      (2 / m₀) * C' * (1 + 2 * MA) * ‖u (cylEndAt z s t)‖ * e := by
    have : 0 ≤ C' * e * (1 + 2 * MA) := by positivity
    calc Real.exp (2 * A p) * (C' * e) * (1 + 2 * MA)
        = Real.exp (2 * A p) * (C' * e * (1 + 2 * MA)) := by ring
      _ ≤ (2 / m₀) * ‖u (cylEndAt z s t)‖ * (C' * e * (1 + 2 * MA)) :=
          mul_le_mul_of_nonneg_right hweight this
      _ = _ := by ring
  refine ⟨hh2.differentiableAt, ?_, ?_⟩
  · have : Ξ p = Real.exp (2 * A p) • Φ p := hid p hpU
    show ‖Ξ p‖ ≤ _
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (2 * A p) * ‖Φ p‖ ≤ Real.exp (2 * A p) * (C' * e) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hΦb' (Real.exp_pos _).le
      _ ≤ Real.exp (2 * A p) * (C' * e) * (1 + 2 * MA) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      _ ≤ _ := hfin
  · show ‖fderiv ℝ Ξ p‖ ≤ _
    rw [hh2.fderiv]
    calc _ ≤ ‖Real.exp (2 * A p) • fderiv ℝ Φ p‖ +
          ‖(Real.exp (2 * A p) • ((2 : ℝ) • (fderiv ℝ Ya p +
            (ε * Q.T) • ContinuousLinearMap.fst ℝ ℝ ℝ))).smulRight (Φ p)‖ := norm_add_le _ _
      _ ≤ Real.exp (2 * A p) * (C' * e) + Real.exp (2 * A p) * (2 * MA) * (C' * e) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            ContinuousLinearMap.norm_smulRight_apply]
          exact add_le_add (mul_le_mul_of_nonneg_left hΦD' (Real.exp_pos _).le)
            (mul_le_mul hDexp hΦb' (norm_nonneg _) (by positivity))
      _ = Real.exp (2 * A p) * (C' * e) * (1 + 2 * MA) := by ring
      _ ≤ _ := hfin

end DCYL

end

open DCYL in
theorem exists_rpow_bound_xiPart_ds_near_puncture_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ δ > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ) - Jtilde H (fun _ => 0) (u ζ))
          (fderiv ℝ u ζ 1)‖ ≤ K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 1) ∧
      ‖fderiv ℝ (fun ζ' : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ') -
          Jtilde H (fun _ => 0) (u ζ')) (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 2) := by
  obtain ⟨b, hb, d, c, ⟨⟨sA, hAsm⟩, hAb⟩, ⟨⟨sW, hWsm⟩, hWb⟩⟩ :=
    exists_hasExpAsymptoticsEnd_cylEndAt_of_isNondegenerateEnd H hH J hJ u z r hr hu Q ε hε hnd
  obtain ⟨hucd, hune, -, -⟩ := hu
  obtain ⟨m₀, hm, hm₀⟩ := exists_pos_le_norm_x hH Q
  have hv1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  have hv2 : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
  obtain ⟨S1, C1, h1⟩ := cyl_decay hH u z r hr hune Q ε c d b hb m₀ hm hm₀ sA hAsm hAb sW hWsm
    hWb _ hv1
  obtain ⟨S2, C2, h2⟩ := cyl_decay hH u z r hr hune Q ε c d b hb m₀ hm hm₀ sA hAsm hAb sW hWsm
    hWb _ hv2
  have hopen : IsOpen (ball z r \ {z}) := isOpen_ball.sdiff isClosed_singleton
  have hcat : ∀ ζ ∈ ball z r \ {z}, ContDiffAt ℝ ∞ u ζ := fun ζ hζ =>
    hucd.contDiffAt (hopen.mem_nhds hζ)
  have hud : ∀ ζ ∈ ball z r \ {z}, DifferentiableAt ℝ u ζ := fun ζ hζ =>
    (hcat ζ hζ).differentiableAt (by simp)
  have hπ : ∀ ζ ∈ ball z r \ {z},
      DifferentiableAt ℝ (fun ζ' => xiW H (u ζ') (fderiv ℝ u ζ' 1)) ζ := by
    intro ζ hζ
    have hΘ : DifferentiableAt ℝ (fun ζ' => xiW H (u ζ')) ζ := by
      have h1 : ContDiffOn ℝ ∞ (xiW H) {y | y ≠ 0} :=
        (contDiffOn_jtilde_of_contDiff H hH (fun _ => ContinuousLinearMap.id ℝ (V n))
          contDiff_const).sub
          (contDiffOn_jtilde_of_contDiff H hH (fun _ => (0 : V n →L[ℝ] V n)) contDiff_const)
      have h2 : ContDiffAt ℝ ∞ (xiW H) (u ζ) :=
        h1.contDiffAt ((isOpen_ne_fun continuous_id continuous_const).mem_nhds (hune ζ hζ))
      exact (h2.differentiableAt (by simp)).comp ζ (hud ζ hζ)
    have hD : DifferentiableAt ℝ (fun ζ' => fderiv ℝ u ζ' 1) ζ :=
      (((hcat ζ hζ).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    exact hΘ.clm_apply hD
  obtain ⟨δ, hδ, K, hK⟩ := norm_le_rpow_of_cylEndAt_bounds u (xiW H) z r hr hud hπ
    (fun ζ => ‖u ζ‖) b (max C1 C2) (max S1 S2) (by
      intro v hv s hs t
      rcases hv with rfl | rfl
      · obtain ⟨a1, a2, a3⟩ := h1 s ((le_max_left _ _).trans hs) t
        refine ⟨a1, a2.trans ?_, a3.trans ?_⟩ <;>
        · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · obtain ⟨a1, a2, a3⟩ := h2 s ((le_max_right _ _).trans hs) t
        refine ⟨a1, a2.trans ?_, a3.trans ?_⟩ <;>
        · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  exact ⟨δ, hδ, b / (2 * π), by positivity, K, fun ζ h0 h1 => hK ζ h0 h1⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V n → V n →L[ℝ] V n)
    (hJ : IsCompatibleXiStructure H J) (u : ℂ → V n) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : IsFiniteEnergyCurve H J (ball z r \ {z}) u) (Q : ReebOrbit H) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hnd : IsNondegenerateEnd H u (cylEndAt z) Q ε) :
    ∃ δ > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ ζ : ℂ, 0 < ‖ζ - z‖ → ‖ζ - z‖ < δ →
      ‖(Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ) - Jtilde H (fun _ => 0) (u ζ))
          (fderiv ℝ u ζ 1)‖ ≤ K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 1) ∧
      ‖fderiv ℝ (fun ζ' : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) (u ζ') -
          Jtilde H (fun _ => 0) (u ζ')) (fderiv ℝ u ζ' 1)) ζ‖ ≤
        K * ‖u ζ‖ * ‖ζ - z‖ ^ (β - 2) :=
  exists_rpow_bound_xiPart_ds_near_puncture_aux H hH J hJ u z r hr hu Q ε hε hnd
