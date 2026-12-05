-- Prove2me | solution 1 for FiniteEnergyPlane.liouville_flow_fderiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:07:45.596485+00:00
-- url     : https://prove2.me/submissions/9e83d4d6-5e3b-49a2-bd3c-207f1eaf1c90

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Theorems.hex_70.hex_08.Thm_FlowCalculus_spatial_differential_hasDerivAt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp

open FiniteEnergyPlane

/-! Basic identities for `j0`, `dot`, `ω₀` (copied, renamed, from the `ka_*` helpers). -/

set_option linter.unusedSimpArgs false

def lrp_sig {n : ℕ} (k : Fin (2 * (n + 1))) : Fin (2 * (n + 1)) :=
  if h : (k : ℕ) % 2 = 0 then ⟨k + 1, by have := k.2; omega⟩ else ⟨k - 1, by have := k.2; omega⟩

def lrp_sgn {n : ℕ} (k : Fin (2 * (n + 1))) : ℝ := if (k : ℕ) % 2 = 0 then -1 else 1

theorem lrp_sig_val {n : ℕ} (k : Fin (2 * (n + 1))) :
    ((lrp_sig k : Fin (2 * (n + 1))) : ℕ) = if (k : ℕ) % 2 = 0 then (k : ℕ) + 1 else (k : ℕ) - 1 := by
  unfold lrp_sig; split_ifs <;> rfl

theorem lrp_sig_sig {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sig (lrp_sig k) = k := by
  ext
  rw [lrp_sig_val, lrp_sig_val]
  split_ifs <;> omega

theorem lrp_sgn_sig {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sgn (lrp_sig k) = - lrp_sgn k := by
  unfold lrp_sgn
  rw [lrp_sig_val]
  split_ifs <;> (try norm_num) <;> omega

theorem lrp_sgn_sq {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sgn k * lrp_sgn k = 1 := by
  unfold lrp_sgn; split_ifs <;> norm_num

def lrp_sigE (n : ℕ) : Equiv.Perm (Fin (2 * (n + 1))) :=
  Function.Involutive.toPerm lrp_sig lrp_sig_sig

theorem lrp_sigE_apply {n : ℕ} (k : Fin (2 * (n + 1))) : lrp_sigE n k = lrp_sig k := rfl

theorem lrp_j0_apply {n : ℕ} (v : V n) (k : Fin (2 * (n + 1))) :
    j0 v k = lrp_sgn k * v (lrp_sig k) := by
  unfold j0 lrp_sgn lrp_sig
  split_ifs <;> simp

theorem lrp_j0_j0 {n : ℕ} (v : V n) : j0 (j0 v) = -v := by
  funext k
  rw [lrp_j0_apply, lrp_j0_apply, lrp_sig_sig, lrp_sgn_sig]
  simp only [Pi.neg_apply]
  have := lrp_sgn_sq k
  linear_combination (-(v k)) * this

theorem lrp_j0_smul {n : ℕ} (a : ℝ) (v : V n) : j0 (a • v) = a • j0 v := by
  funext k; simp only [lrp_j0_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem lrp_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [lrp_j0_apply, Pi.add_apply]; ring

theorem lrp_j0_sub {n : ℕ} (u v : V n) : j0 (u - v) = j0 u - j0 v := by
  funext k; simp only [lrp_j0_apply, Pi.sub_apply]; ring

theorem lrp_dot_comm {n : ℕ} (u v : V n) : dot u v = dot v u := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem lrp_dot_smul_right {n : ℕ} (a : ℝ) (u v : V n) : dot u (a • v) = a * dot u v := by
  unfold dot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrp_dot_smul_left {n : ℕ} (a : ℝ) (u v : V n) : dot (a • u) v = a * dot u v := by
  rw [lrp_dot_comm, lrp_dot_smul_right, lrp_dot_comm]

theorem lrp_dot_add_right {n : ℕ} (u v w : V n) : dot u (v + w) = dot u v + dot u w := by
  unfold dot; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrp_dot_add_left {n : ℕ} (u v w : V n) : dot (v + w) u = dot v u + dot w u := by
  rw [lrp_dot_comm, lrp_dot_add_right, lrp_dot_comm, lrp_dot_comm u]

theorem lrp_dot_sub_right {n : ℕ} (u v w : V n) : dot u (v - w) = dot u v - dot u w := by
  unfold dot; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp; ring)

theorem lrp_dot_sub_left {n : ℕ} (u v w : V n) : dot (v - w) u = dot v u - dot w u := by
  rw [lrp_dot_comm, lrp_dot_sub_right, lrp_dot_comm, lrp_dot_comm u]

theorem lrp_dot_neg_right {n : ℕ} (u v : V n) : dot u (-v) = - dot u v := by
  unfold dot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => by simp)

theorem lrp_dot_neg_left {n : ℕ} (u v : V n) : dot (-u) v = - dot u v := by
  rw [lrp_dot_comm, lrp_dot_neg_right, lrp_dot_comm]

theorem lrp_dot_j0_left {n : ℕ} (u v : V n) : dot (j0 u) v = - dot u (j0 v) := by
  unfold dot
  rw [← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (lrp_sigE n)]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [lrp_sigE_apply, lrp_j0_apply, lrp_sig_sig, lrp_sgn_sig]
  ring

theorem lrp_dot_j0_j0 {n : ℕ} (u v : V n) : dot (j0 u) (j0 v) = dot u v := by
  rw [lrp_dot_j0_left, lrp_j0_j0, lrp_dot_neg_right, neg_neg]

theorem lrp_dot_self_j0 {n : ℕ} (u : V n) : dot u (j0 u) = 0 := by
  have := lrp_dot_j0_left u u
  rw [lrp_dot_comm] at this
  linarith

theorem lrp_clm_apply {n : ℕ} (L : V n →L[ℝ] ℝ) (v : V n) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show (Pi.single k (v k) : V n) = v k • Pi.single k 1 by
    rw [← Pi.single_smul]; simp]
  rw [map_smul, smul_eq_mul]

theorem lrp_fderiv_eq_dot {n : ℕ} (H : V n → ℝ) (x v : V n) :
    fderiv ℝ H x v = dot (grad H x) v := by
  rw [lrp_clm_apply]; unfold dot grad
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem lrp_liouville_ham {n : ℕ} (H : V n → ℝ) (x : V n) :
    liouville x (hamVF H x) = fderiv ℝ H x x / 2 := by
  unfold liouville omega0 hamVF
  rw [lrp_dot_j0_j0, lrp_fderiv_eq_dot, lrp_dot_comm]

theorem lrp_reeb_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : x ∈ energySurface H) :
    0 < liouville x (hamVF H x) ∧ liouville x (reeb H x) = 1 ∧ fderiv ℝ H x (reeb H x) = 0 ∧
      ∀ w : V n, fderiv ℝ H x w = 0 → omega0 (reeb H x) w = 0 := by
  have hpos : 0 < liouville x (hamVF H x) := by
    rw [lrp_liouville_ham]; have := hH.2.2 x hx; linarith
  refine ⟨hpos, ?_, ?_, ?_⟩
  · unfold reeb
    have : liouville x ((liouville x (hamVF H x))⁻¹ • hamVF H x) =
        (liouville x (hamVF H x))⁻¹ * liouville x (hamVF H x) := by
      unfold liouville omega0; rw [lrp_dot_smul_right]; ring
    rw [this, inv_mul_cancel₀ hpos.ne']
  · unfold reeb hamVF
    rw [map_smul, lrp_fderiv_eq_dot, lrp_dot_self_j0, smul_zero]
  · intro w hw
    unfold reeb hamVF omega0
    rw [lrp_j0_smul, lrp_j0_j0, lrp_dot_smul_left, lrp_dot_neg_left,
      ← lrp_fderiv_eq_dot, hw]; ring

theorem lrp_om_add_left {n : ℕ} (u v w : V n) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  unfold omega0; rw [lrp_j0_add, lrp_dot_add_left]
theorem lrp_om_add_right {n : ℕ} (u v w : V n) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  unfold omega0; rw [lrp_dot_add_right]
theorem lrp_om_sub_left {n : ℕ} (u v w : V n) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  unfold omega0; rw [lrp_j0_sub, lrp_dot_sub_left]
theorem lrp_om_sub_right {n : ℕ} (u v w : V n) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  unfold omega0; rw [lrp_dot_sub_right]
theorem lrp_om_smul_left {n : ℕ} (a : ℝ) (u w : V n) : omega0 (a • u) w = a * omega0 u w := by
  unfold omega0; rw [lrp_j0_smul, lrp_dot_smul_left]
theorem lrp_om_smul_right {n : ℕ} (a : ℝ) (u w : V n) : omega0 w (a • u) = a * omega0 w u := by
  unfold omega0; rw [lrp_dot_smul_right]
theorem lrp_om_anti {n : ℕ} (u v : V n) : omega0 u v = - omega0 v u := by
  unfold omega0; rw [lrp_dot_j0_left, lrp_dot_comm]
theorem lrp_om_self {n : ℕ} (u : V n) : omega0 u u = 0 := by
  have := lrp_om_anti u u; linarith

set_option autoImplicit false

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

noncomputable section

/-- `ω₀` on `V n` as a continuous bilinear map. -/
def lrfOm (n : ℕ) : V n →L[ℝ] V n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V n →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ omega0 lrp_om_add_left lrp_om_smul_left
        (fun m n₁ n₂ => lrp_om_add_right n₁ n₂ m) (fun c m n => lrp_om_smul_right c n m))

theorem lrfOm_apply {n : ℕ} (x v : V n) : lrfOm n x v = omega0 x v := by
  simp [lrfOm]

theorem lrf_hasDerivAt_omega0 {n : ℕ} {a b : ℝ → V n} {a' b' : V n} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => omega0 (a s) (b s)) (omega0 a' (b t) + omega0 (a t) b') t := by
  have hc : HasDerivAt (fun s => lrfOm n (a s)) (lrfOm n a') t := by
    have := HasFDerivAt.comp_hasDerivAt (x := t) (lrfOm n).hasFDerivAt ha
    exact this
  have := hc.clm_apply hb
  simp only [lrfOm_apply] at this
  exact this

/-- Differentiating `ω₀(z, X z) ≡ 2` near `z`. -/
theorem lrf_omega0_deriv_zero {n : ℕ} (X : V n → V n) (hX : Differentiable ℝ X) (z : V n)
    (hz : ∀ᶠ u in 𝓝 z, liouville u (X u) = 1) (w : V n) :
    omega0 w (X z) + omega0 z (fderiv ℝ X z w) = 0 := by
  set u : ℝ → V n := fun r => z + r • w with hu
  have hu' : HasDerivAt u w 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
    rw [one_smul] at h
    exact h
  have hu0 : u 0 = z := by simp [hu]
  have hXu : HasDerivAt (fun r => X (u r)) (fderiv ℝ X z w) 0 := by
    have := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := X)
      (by rw [hu0]; exact (hX z).hasFDerivAt) hu'
    exact this
  have h1 := lrf_hasDerivAt_omega0 hu' hXu
  rw [hu0] at h1
  have hcont : Tendsto u (𝓝 0) (𝓝 z) := by
    have := hu'.continuousAt.tendsto
    rwa [hu0] at this
  have hev : (fun r => omega0 (u r) (X (u r))) =ᶠ[𝓝 0] fun _ => (2 : ℝ) := by
    filter_upwards [hcont.eventually hz] with r hr
    unfold liouville at hr
    linarith
  have h2 : HasDerivAt (fun r => omega0 (u r) (X (u r))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (2 : ℝ)).congr_of_eventuallyEq hev
  exact h1.unique h2

theorem liouville_flow_fderiv_eq_aux {n : ℕ} (H : V n → ℝ) (hH : Differentiable ℝ H)
    (X : V n → V n) (hX : ContDiff ℝ ∞ X) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hlam : ∀ y ∈ energySurface H, ∀ᶠ z in 𝓝 y, liouville z (X z) = 1)
    (hom : ∀ y ∈ energySurface H, ∀ w, fderiv ℝ H y w = 0 → omega0 (X y) w = 0) :
    ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  intro t x hx v hv
  have hXd : Differentiable ℝ X := hX.differentiable (by simp)
  have hdiff : ∀ s, Differentiable ℝ (Φ s) := fun s =>
    ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) : _)
  have hX' : ContDiff ℝ ∞ (fun p : ℝ × V n => (fun (_ : ℝ) y => X y) p.1 p.2) :=
    hX.comp contDiff_snd
  have hw : ∀ s, HasDerivAt (fun r => fderiv ℝ (Φ r) x v)
      (fderiv ℝ X (Φ s x) (fderiv ℝ (Φ s) x v)) s := fun s =>
    FlowCalculus.spatial_differential_hasDerivAt (fun _ y => X y) hX' Φ hΦ hflow s x v
  have hS : ∀ s, Φ s x ∈ energySurface H := fun s => by
    simp only [energySurface, Set.mem_setOf_eq] at hx ⊢
    rw [hHΦ, hx]
  have hker : ∀ s, fderiv ℝ H (Φ s x) (fderiv ℝ (Φ s) x v) = 0 := by
    intro s
    have hfun : (fun y => H (Φ s y)) = H := funext fun y => hHΦ s y
    have hc := fderiv_comp (𝕜 := ℝ) (g := H) (f := Φ s) x (hH (Φ s x)) (hdiff s x)
    have : fderiv ℝ (H ∘ Φ s) x v = fderiv ℝ H x v := by
      rw [show H ∘ Φ s = H from hfun]
    rw [hc, ContinuousLinearMap.comp_apply] at this
    rw [this, hv]
  have hf : ∀ s, HasDerivAt (fun r => omega0 (Φ r x) (fderiv ℝ (Φ r) x v)) 0 s := by
    intro s
    have h := lrf_hasDerivAt_omega0 (hflow s x) (hw s)
    have hid := lrf_omega0_deriv_zero X hXd (Φ s x) (hlam _ (hS s)) (fderiv ℝ (Φ s) x v)
    have hanti := lrp_om_anti (fderiv ℝ (Φ s) x v) (X (Φ s x))
    have hz := hom _ (hS s) _ (hker s)
    have : omega0 (X (Φ s x)) (fderiv ℝ (Φ s) x v) +
        omega0 (Φ s x) (fderiv ℝ X (Φ s x) (fderiv ℝ (Φ s) x v)) = 0 := by linarith
    rw [this] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  have hΦid : Φ 0 = id := funext hΦ0
  simp only [hΦid, fderiv_id, ContinuousLinearMap.id_apply, id] at hconst
  unfold liouville
  rw [hconst]

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem solution {n : ℕ} (H : V n → ℝ) (hH : Differentiable ℝ H)
    (X : V n → V n) (hX : ContDiff ℝ ∞ X) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hlam : ∀ y ∈ energySurface H, ∀ᶠ z in 𝓝 y, liouville z (X z) = 1)
    (hom : ∀ y ∈ energySurface H, ∀ w, fderiv ℝ H y w = 0 → omega0 (X y) w = 0) :
    ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v :=
  liouville_flow_fderiv_eq_aux H hH X hX Φ hΦ hΦ0 hflow hHΦ hlam hom
