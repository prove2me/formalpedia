-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_ode_unique_for_continuous_cumulants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:25:46.026514+00:00
-- url     : https://prove2.me/submissions/4d0312f3-b67b-4ad4-8d0b-284166745cfa

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

open Set Kyprianou.Ch10
set_option autoImplicit false

/-! PaperLib's positive-branch uniqueness motivates this adapter. Convexity
of the Chapter 10 mechanism gives local Lipschitz bounds on positive
ranges even when the large-jump first moment is infinite. -/
private theorem positive_scalar_flow_uniqueness_of_convex
    (f y z : ℝ → ℝ)
    (hf : ConvexOn ℝ (Ioi 0) f)
    (h0 : y 0 = z 0)
    (hy : ∀ t ≥ 0, 0 < y t ∧ HasDerivWithinAt y (-(f (y t))) (Ici 0) t)
    (hz : ∀ t ≥ 0, 0 < z t ∧ HasDerivWithinAt z (-(f (z t))) (Ici 0) t)
    (T : ℝ) (hT : 0 ≤ T) : y T = z T := by
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hy t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht =>
    (hz t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hne : (Icc 0 T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨a,ha,hya⟩ := isCompact_Icc.exists_isMinOn hne hyc
  obtain ⟨b,hb,hza⟩ := isCompact_Icc.exists_isMinOn hne hzc
  obtain ⟨c,hc,hyb⟩ := isCompact_Icc.exists_isMaxOn hne hyc
  obtain ⟨d,hd,hzb⟩ := isCompact_Icc.exists_isMaxOn hne hzc
  let l := min (y a) (z b)
  let r := max (y c) (z d)
  have hl : 0 < l := lt_min (hy a ha.1).1 (hz b hb.1).1
  have hsub : Icc l r ⊆ Ioi 0 := fun _ hx => hl.trans_le hx.1
  obtain ⟨K,hK⟩ := (hf.locallyLipschitzOn isOpen_Ioi).mono hsub |>.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hY (t : ℝ) (ht : t ∈ Icc 0 T) : y t ∈ Icc l r :=
    ⟨(min_le_left _ _).trans (hya ht), (hyb ht).trans (le_max_left _ _)⟩
  have hZ (t : ℝ) (ht : t ∈ Icc 0 T) : z t ∈ Icc l r :=
    ⟨(min_le_right _ _).trans (hza ht), (hzb ht).trans (le_max_right _ _)⟩
  have hDiff (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => y s - z s) (-(f (y t)) - -(f (z t))) (Ici t) t :=
    ((hy t ht.1).2.sub (hz t ht.1).2).mono (Ici_subset_Ici.mpr ht.1)
  have hNorm (t : ℝ) (ht : t ∈ Ico 0 T) :
      ‖-(f (y t)) - -(f (z t))‖ ≤ K * ‖y t - z t‖ := by
    have htc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hLip := hK.dist_le_mul _ (hY t htc) _ (hZ t htc)
    rw [show -(f (y t)) - -(f (z t)) = -(f (y t) - f (z t)) by ring, norm_neg]
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hLip
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hyc.sub hzc) hDiff (sub_eq_zero.mpr h0) hNorm T ⟨hT, le_rfl⟩)
private theorem branching_ode_positive_uniqueness_without_moment
    (T : Mechanism.Parameters)
    (u v : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hv : Mechanism.HasCumulantODE v T) (θ : Time)
    (hpu : ∀ s ≥ 0, 0 < u s θ) (hpv : ∀ s ≥ 0, 0 < v s θ)
    (t : ℝ) (ht : 0 ≤ t) :
    u t θ = v t θ := by
  let f := fun z : ℝ => Mechanism.psi T z.toNNReal
  have hf : ConvexOn ℝ (Ioi 0) f :=
    (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2.subset
      Ioi_subset_Ici_self (convex_Ioi _)
  exact positive_scalar_flow_uniqueness_of_convex f (fun s => u s θ) (fun s => v s θ) hf
    ((hu.1 θ).trans (hv.1 θ).symm)
    (fun s hs => ⟨hpu s hs,(hu.2 s hs θ).2⟩)
    (fun s hs => ⟨hpv s hs,(hv.2 s hs θ).2⟩) t ht

private theorem positive_initial_cumulant_stays_positive
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t) :
    0 < u t θ := by
  let f := fun z : ℝ => Mechanism.psi T z.toNNReal
  let y := fun s : ℝ => u s θ
  have hc : ConvexOn ℝ (Ici 0) f :=
    (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hf0 : f 0 ≤ 0 := by
    simp [f, Mechanism.psi, Mechanism.jumpIntegrand]
  have hy : ContinuousOn y (Icc 0 t) := fun s hs =>
    (hu.2 s hs.1 θ).2.continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨r, hr, hR⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) t).Nonempty from ⟨0, le_rfl, ht⟩) hy
  let R := max 1 (y r)
  have hRp : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let K := f R / R
  have hBd (z : ℝ) (hz : 0 ≤ z) (hzR : z ≤ R) : f z ≤ K * z := by
    have ha : 0 ≤ z/R := div_nonneg hz hRp.le
    have hb : 0 ≤ 1 - z/R := sub_nonneg.mpr ((div_le_iff₀ hRp).mpr (by simpa using hzR))
    have h := hc.2 (show R ∈ Ici (0:ℝ) from hRp.le) (show (0:ℝ) ∈ Ici 0 by simp)
      ha hb (show z/R + (1-z/R) = 1 by ring)
    have hEq : (z/R) • R + (1-z/R) • (0:ℝ) = z := by
      rw [smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hRp.ne']
    rw [hEq, smul_eq_mul, smul_eq_mul] at h
    calc f z ≤ (z/R)*f R + (1-z/R)*f 0 := h
      _ ≤ (z/R)*f R := by linarith [mul_nonpos_of_nonneg_of_nonpos hb hf0]
      _ = K*z := by dsimp [K]; ring
  let Z := fun s : ℝ => Real.exp (K*s) * y s
  have hDiff (s : ℝ) (hs : s ∈ interior (Icc 0 t)) :
      HasDerivAt Z (Real.exp (K*s) * (K * y s - f (y s))) s := by
    rw [interior_Icc] at hs
    have hY : HasDerivAt y (-(f (y s))) s :=
      (hu.2 s hs.1.le θ).2.hasDerivAt
        (Filter.mem_of_superset (Ioi_mem_nhds hs.1) Ioi_subset_Ici_self)
    have hE : HasDerivAt (fun q : ℝ => Real.exp (K*q)) (Real.exp (K*s)*K) s := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id s).const_mul K).exp)
    exact (hE.mul hY).congr_deriv (by ring)
  have hZc : ContinuousOn Z (Icc 0 t) := (by fun_prop : Continuous (fun s : ℝ => Real.exp (K*s))).continuousOn.mul hy
  have hM : MonotoneOn Z (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hZc
      (fun s hs => (hDiff s hs).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(hDiff s hs).deriv]
    have hs' := interior_subset (s := Icc (0:ℝ) t) hs
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
      (hBd (y s) (hu.2 s hs'.1 θ).1 ((hR hs').trans (le_max_right _ _))))
  have hZ0 : 0 < Z 0 := by
    simpa [Z, y, hu.1] using (show (0 : ℝ) < θ by exact_mod_cast hθ)
  have hp := hZ0.trans_le (hM ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (K*t))).mp hp

private theorem branching_ode_unique_at_positive_parameter
    (T : Mechanism.Parameters)
    (u v : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hv : Mechanism.HasCumulantODE v T) (θ : Time) (hθ : 0 < θ)
    (t : ℝ) (ht : 0 ≤ t) :
    u t θ = v t θ :=
  branching_ode_positive_uniqueness_without_moment T u v hu hv θ
    (positive_initial_cumulant_stays_positive T u hu θ hθ)
    (positive_initial_cumulant_stays_positive T v hv θ hθ) t ht

theorem solution
    (T : Mechanism.Parameters)
    (u v : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hv : Mechanism.HasCumulantODE v T)
    (t : ℝ) (ht : 0 ≤ t) (hcu : Continuous (u t)) (hcv : Continuous (v t))
    (θ : Time) :
    u t θ = v t θ := by
  have he : EqOn (u t) (v t) (Ioi (0 : Time)) := fun q hq =>
    branching_ode_unique_at_positive_parameter T u v hu hv q hq t ht
  have hc := he.closure hcu hcv
  rw [closure_Ioi] at hc
  exact hc (show θ ∈ Ici 0 by simp)
