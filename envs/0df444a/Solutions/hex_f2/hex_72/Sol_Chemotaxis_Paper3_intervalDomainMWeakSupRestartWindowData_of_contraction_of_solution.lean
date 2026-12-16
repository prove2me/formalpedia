-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainMWeakSupRestartWindowData_of_contraction_of_solution
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:06:44.515145+00:00
-- url     : https://prove2.me/submissions/010a1724-dc7a-42d7-a8da-6f8ea47d7851

import Definitions.hex_a8.hex_74.Def_Chemotaxis_Paper3_IntervalDomainMWeakSupBootstrap
import Definitions.hex_2c.hex_51.Def_Chemotaxis_Paper3_IntervalDomainWeakSupBootstrap
import Mathlib
import Theorems.hex_6d.hex_13.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classical_restart_diff_bound
import Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalDomain
attribute [simp] intervalDomainPoint_zero_le intervalDomainPoint_le_one
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The one-sided normal derivative of a **constant** function vanishes at either
endpoint: on a within-neighbourhood of the endpoint the lift agrees with the
constant `c`, so the one-sided derivative equals `derivWithin (fun _ => c) = 0`. -/
theorem intervalDomainNormalDeriv_const_endpoint_zero (c : ℝ)
    {x : intervalDomainPoint} (hx : x.1 = 0 ∨ x.1 = 1) :
    intervalDomainNormalDeriv (fun _ : intervalDomainPoint => c) x = 0 := by
  have hmem0 : ∀ᶠ y in 𝓝[Set.Ici (0 : ℝ)] (0 : ℝ), y ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with y hy1 hy2 using ⟨hy1, hy2⟩
  have hmem1 : ∀ᶠ y in 𝓝[Set.Iic (1 : ℝ)] (1 : ℝ), y ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with y hy1 hy2 using ⟨hy2, hy1⟩
  unfold intervalDomainNormalDeriv
  rcases hx with h0 | h1
  · rw [if_pos h0]
    have hEq : intervalDomainLift (fun _ : intervalDomainPoint => c)
        =ᶠ[𝓝[Set.Ici (0 : ℝ)] (0 : ℝ)] (fun _ => c) := by
      filter_upwards [hmem0] with y hy
      simp [intervalDomainLift, hy]
    rw [hEq.derivWithin_eq_of_mem Set.self_mem_Ici]
    simp
  · have h0' : x.1 ≠ 0 := by rw [h1]; norm_num
    rw [if_neg h0', if_pos h1]
    have hEq : intervalDomainLift (fun _ : intervalDomainPoint => c)
        =ᶠ[𝓝[Set.Iic (1 : ℝ)] (1 : ℝ)] (fun _ => c) := by
      filter_upwards [hmem1] with y hy
      simp [intervalDomainLift, hy]
    rw [hEq.derivWithin_eq_of_mem Set.self_mem_Iic]
    simp
end Chemotaxis.IntervalDomain
end
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub (f x) (g x)).trans
    (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Filter Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the open interior `(0,1)` the zero-extended lift of a constant agrees with
that constant on a neighbourhood, so its derivative vanishes. -/
lemma lift_const_deriv_interior (c : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (intervalDomainLift (fun _ : intervalDomainPoint => c)) x = 0 := by
  have hloc : intervalDomainLift (fun _ : intervalDomainPoint => c) =ᶠ[𝓝 x]
      (fun _ => c) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy; simp [intervalDomainLift, hy]
  rw [hloc.deriv_eq]; simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The constant lift is discontinuous at the left endpoint `0` when `c ≠ 0`
(left limit `0`, value `c`). -/
lemma not_contAt_zero (c : ℝ) (hc : c ≠ 0) :
    ¬ ContinuousAt (intervalDomainLift (fun _ : intervalDomainPoint => c)) 0 := by
  intro hcont
  have hval0 : intervalDomainLift (fun _ : intervalDomainPoint => c) 0 = c := by
    simp [intervalDomainLift]
  have hleft : Tendsto (intervalDomainLift (fun _ : intervalDomainPoint => c))
      (𝓝[Set.Iio 0] (0 : ℝ)) (𝓝 c) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
    rwa [hval0] at this
  have hzero : Tendsto (intervalDomainLift (fun _ : intervalDomainPoint => c))
      (𝓝[Set.Iio 0] (0 : ℝ)) (𝓝 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyneg : y < 0 := hy
    have : y ∉ Set.Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc, not_and, not_le]; intro h0; linarith
    simp [intervalDomainLift, this]
  have : (𝓝[Set.Iio (0 : ℝ)] (0 : ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact hc (tendsto_nhds_unique hleft hzero)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The constant lift is discontinuous at the right endpoint `1` when `c ≠ 0`. -/
lemma not_contAt_one (c : ℝ) (hc : c ≠ 0) :
    ¬ ContinuousAt (intervalDomainLift (fun _ : intervalDomainPoint => c)) 1 := by
  intro hcont
  have hval1 : intervalDomainLift (fun _ : intervalDomainPoint => c) 1 = c := by
    simp [intervalDomainLift]
  have hright : Tendsto (intervalDomainLift (fun _ : intervalDomainPoint => c))
      (𝓝[Set.Ioi 1] (1 : ℝ)) (𝓝 c) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    rwa [hval1] at this
  have hzero : Tendsto (intervalDomainLift (fun _ : intervalDomainPoint => c))
      (𝓝[Set.Ioi 1] (1 : ℝ)) (𝓝 0) := by
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hygt : 1 < y := hy
    have : y ∉ Set.Icc (0 : ℝ) 1 := by
      simp only [Set.mem_Icc, not_and, not_le]; intro _; linarith
    simp [intervalDomainLift, this]
  have : (𝓝[Set.Ioi (1 : ℝ)] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hc (tendsto_nhds_unique hright hzero)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The (full, two-sided) endpoint derivative of a constant lift vanishes: for
`c = 0` the lift is globally `0`; for `c ≠ 0` it is not differentiable there, so
`deriv` is its junk value `0`. -/
lemma lift_const_deriv_endpoint (c : ℝ) {e : ℝ} (he : e = 0 ∨ e = 1) :
    deriv (intervalDomainLift (fun _ : intervalDomainPoint => c)) e = 0 := by
  by_cases hc : c = 0
  · subst hc
    have : intervalDomainLift (fun _ : intervalDomainPoint => (0 : ℝ)) = fun _ => 0 := by
      ext y; simp [intervalDomainLift]
    rw [this]; simp
  · apply deriv_zero_of_not_differentiableAt
    intro hdiff
    rcases he with h | h
    · exact not_contAt_zero c hc (h ▸ hdiff.continuousAt)
    · exact not_contAt_one c hc (h ▸ hdiff.continuousAt)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The lift of a constant agrees with that constant on `[0,1]`. -/
lemma lift_const_eqOn (c : ℝ) :
    Set.EqOn (intervalDomainLift (fun _ : intervalDomainPoint => c))
      (fun _ => c) (Set.Icc (0 : ℝ) 1) := fun y hy => by simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The interior derivative tends to `0` at the left endpoint `0⁺`. -/
lemma tendsto_deriv_zero_right (c : ℝ) :
    Tendsto (deriv (intervalDomainLift (fun _ : intervalDomainPoint => c)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y hy1 hy2
  exact (lift_const_deriv_interior c ⟨hy1, hy2⟩).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The interior derivative tends to `0` at the right endpoint `1⁻`. -/
lemma tendsto_deriv_zero_left (c : ℝ) :
    Tendsto (deriv (intervalDomainLift (fun _ : intervalDomainPoint => c)))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y hy1 hy2
  exact (lift_const_deriv_interior c ⟨hy2, hy1⟩).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma const_classicalRegularity (cu cv : ℝ) (T : ℝ) :
    intervalDomainClassicalRegularity T
      (fun (_ : ℝ) (_ : intervalDomainPoint) => cu)
      (fun (_ : ℝ) (_ : intervalDomainPoint) => cv) := by
  have hcd : ∀ c : ℝ, ContDiffOn ℝ 2
      (intervalDomainLift (fun _ : intervalDomainPoint => c)) (Set.Icc (0 : ℝ) 1) :=
    fun c => (contDiffOn_const (c := c)).congr (lift_const_eqOn c)
  have hcd' : ∀ c : ℝ, ContDiffOn ℝ 2
      (intervalDomainLift (fun _ : intervalDomainPoint => c)) (Set.Ioo (0 : ℝ) 1) :=
    fun c => (hcd c).mono Set.Ioo_subset_Icc_self
  have htd : ∀ c : ℝ, (Function.uncurry (fun (t : ℝ) (x : ℝ) =>
      deriv (fun s : ℝ => intervalDomainLift (fun _ : intervalDomainPoint => c) x) t))
      = fun _ => 0 := by intro c; funext q; simp [Function.uncurry]
  have hsf : ∀ c : ℝ, ContinuousOn (Function.uncurry (fun (_ : ℝ) (x : ℝ) =>
      intervalDomainLift (fun _ : intervalDomainPoint => c) x))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro c
    apply ContinuousOn.congr (continuousOn_const (c := c))
    rintro ⟨t, x⟩ hp; simp [Function.uncurry, intervalDomainLift, hp.2]
  have hslice : ∀ (c : ℝ) (x : intervalDomainPoint),
      ContinuousOn (fun s : ℝ => deriv (fun r : ℝ =>
        (fun (_ : ℝ) (_ : intervalDomainPoint) => c) r x) s) (Set.Ioo (0 : ℝ) T) := by
    intro c x
    have : (fun s : ℝ => deriv (fun r : ℝ =>
        (fun (_ : ℝ) (_ : intervalDomainPoint) => c) r x) s) = fun _ => 0 := by
      funext s; simp
    rw [this]; exact continuousOn_const
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _; exact ⟨hcd' cu, hcd' cv⟩
  · intro x t _; exact ⟨⟨by simp, by simp⟩, hslice cu x, hslice cv x⟩
  · exact ⟨by rw [htd cu]; exact continuousOn_const, by rw [htd cv]; exact continuousOn_const⟩
  · intro t _
    exact ⟨⟨tendsto_deriv_zero_right cu, tendsto_deriv_zero_left cu⟩,
      tendsto_deriv_zero_right cv, tendsto_deriv_zero_left cv⟩
  · intro t _
    exact ⟨⟨hcd cu, lift_const_deriv_endpoint cu (Or.inl rfl),
        lift_const_deriv_endpoint cu (Or.inr rfl)⟩,
      hcd cv, lift_const_deriv_endpoint cv (Or.inl rfl),
        lift_const_deriv_endpoint cv (Or.inr rfl)⟩
  · exact ⟨by rw [htd cu]; exact continuousOn_const, by rw [htd cv]; exact continuousOn_const⟩
  · exact ⟨hsf cu, hsf cv⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The Laplacian of a constant vanishes on the open interior. -/
lemma const_lap_interior (c : ℝ) {x : intervalDomainPoint} (hx : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainLaplacian (fun _ : intervalDomainPoint => c) x = 0 := by
  unfold intervalDomainLaplacian
  have hloc : (fun y : ℝ => deriv (intervalDomainLift (fun _ : intervalDomainPoint => c)) y)
      =ᶠ[𝓝 x.1] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact lift_const_deriv_interior c hy
  rw [hloc.deriv_eq]; simp
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator conjugateDuhamel_sup_bound conjugateDuhamel_diff_sup_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem chemFluxMLipschitzConstant_nonneg
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) :
    0 ≤ chemFluxMLipschitzConstant p c M := by
  have hM : 0 ≤ M := hc.le.trans hcM
  have hLm : 0 ≤ powerLip p.m c M := powerLip_nonneg p.hm hc hcM
  have hLγ : 0 ≤ powerLip p.γ c M := powerLip_nonneg p.hγ hc hcM
  unfold chemFluxMLipschitzConstant
  have hBG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  have hLR : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  exact add_nonneg
    (add_nonneg (mul_nonneg hLm hBG)
      (mul_nonneg (Real.rpow_nonneg hM _) hLG))
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hM _) hBG) p.hβ) hLR)
end Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The resolver coefficient equals the cosine coefficient of the actual
chemical slice for the faithful domain. -/
theorem solution_v_resolverCoeff_eqM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (intervalNeumannResolverCoeff p (u t) k).re =
      cosineCoeffs (intervalDomainLift (v t)) k := by
  classical
  set Iv : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) * intervalDomainLift (v t) x with hIv
  set Is : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) *
      (p.ν * intervalDomainLift (u t) x ^ p.γ) with hIs
  set fac : ℝ := if k = 0 then (1 : ℝ) else 2 with hfac
  have hden_pos : 0 < p.μ + ((k : ℝ) * Real.pi) ^ 2 :=
    add_pos_of_pos_of_nonneg p.hμ (sq_nonneg _)
  have hB : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv = Is :=
    solution_v_rawCoeff_ellipticM hsol ht k
  have hres := intervalNeumannResolverCoeff_elliptic p (u t) k
  have hresRe :
      (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
          (intervalNeumannResolverCoeff p (u t) k).re =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast
      ring
    have hk := congrArg Complex.re hres
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k =
      ((k : ℝ) * Real.pi) ^ 2 := by
    change (k : ℝ) ^ 2 * Real.pi ^ 2 = _
    ring
  rw [hlam] at hresRe
  rw [sourceCoeff_re_eq] at hresRe
  rw [cosineCoeffs_lift_eq]
  have hIvfac : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) = fac * Is := by
    rw [show (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) =
      fac * ((p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv) by ring, hB]
  have hcancel : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (intervalNeumannResolverCoeff p (u t) k).re =
      (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) := by
    rw [hIvfac]
    rw [← hfac, ← hIs] at hresRe
    exact hresRe
  exact mul_left_cancel₀ (ne_of_gt hden_pos) hcancel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise resolver identification on the open spatial interval. -/
theorem solution_v_eq_resolver_pointwiseM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  obtain ⟨hC2v, hbc0, hbc1⟩ := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := (hreg.2.2.2.1 t ht).2
  let F : ℝ → ℝ := liftRepr (v t)
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  have hFeqOn : ∀ y ∈ Icc (0 : ℝ) 1,
      F y = intervalDomainLift (v t) y := fun y hy => liftRepr_eq_on_Icc hy
  have hFcoeff : ∀ k,
      cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hsrcL2 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hRsum := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 x
  have hinv : HasSum
      (fun k => unitIntervalCosineMode k x * cosineCoeffs F k) (F x) :=
    intervalCosine_hasSum_pointwise F hFcont hx hFsum
  have hterm : ∀ k : ℕ,
      unitIntervalCosineMode k x * cosineCoeffs F k =
        (intervalNeumannResolverCoeff p (u t) k).re *
          unitIntervalCosineMode k x := by
    intro k
    rw [hFcoeff k, ← solution_v_resolverCoeff_eqM hsol ht k]
    ring
  have hinv' : HasSum
      (fun k => (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x) (F x) := by
    refine hinv.congr_fun ?_
    intro k
    exact (hterm k).symm
  rw [show intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x by simp only [intervalNeumannResolverR],
    hinv'.tsum_eq, hFeqOn x (Ioo_subset_Icc_self hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical derivative agrees with the resolver gradient on the closed
unit interval; endpoint equality is the common Neumann value zero. -/
theorem solution_lift_v_deriv_eq_resolverGrad_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.1]
    exact (Chemotaxis.Paper2.resolverGradReal_zero p (u t)).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.2]
      exact (Chemotaxis.Paper2.resolverGradReal_one p (u t)).symm
    · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
        (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
      have hRderiv :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont hxIoo
      have hEq : intervalDomainLift (v t) =ᶠ[nhds x]
          fun z => intervalDomainLift (intervalNeumannResolverR p (u t)) z := by
        refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) ?_
        intro z hz
        have hzIcc := Ioo_subset_Icc_self hz
        simpa [intervalDomainLift, hzIcc] using
          (solution_v_eq_resolver_pointwiseM hsol ht hz).symm
      rw [hEq.deriv_eq, hRderiv.deriv]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasContinuousSlices
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasContinuousSlices h (classicalRestartTrajectoryM a h u) := by
  intro r _ _
  have hfield := restartField_continuous hsol ha hh hahT u (Or.inl rfl)
  have hcomp : Continuous (fun x : intervalDomainPoint =>
      restartField a h u r x.1) :=
    hfield.comp (continuous_const.prodMk continuous_subtype_val)
  have heq : (fun x : intervalDomainPoint => restartField a h u r x.1) =
      classicalRestartTrajectoryM a h u r := by
    funext x
    simp [restartField, classicalRestartTrajectoryM, clamp01_eq_self x.2,
      intervalDomainLift]
  rwa [heq] at hcomp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasJointMeasurability
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasJointMeasurability (classicalRestartTrajectoryM a h u) := by
  have hfield := (restartField_continuous hsol ha hh hahT
    u (Or.inl rfl)).measurable
  have heq : (fun q : ℝ × ℝ =>
      intervalDomainLift (classicalRestartTrajectoryM a h u q.1) q.2) =
      fun q : ℝ × ℝ =>
        if q.2 ∈ Icc (0 : ℝ) 1 then restartField a h u q.1 q.2 else 0 := by
    funext q
    by_cases hq : q.2 ∈ Icc (0 : ℝ) 1
    · simp [intervalDomainLift, hq, classicalRestartTrajectoryM,
        restartField, clamp01_eq_self hq]
    · simp [intervalDomainLift, hq]
  unfold HasJointMeasurability
  rw [heq]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    hfield measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the classical general-`m` flux is the
resolver-based flux used by the faithful conjugate mild map. -/
theorem restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxMLifted p (classicalRestartTrajectoryM a h u r) y := by
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hy
  have htraj : classicalRestartTrajectoryM a h u r = u (a + r) :=
    classicalRestartTrajectoryM_eq hr
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero := Chemotaxis.Paper2.resolverGradReal_zero p (u (a + r))
    unfold restartFluxM chemFluxMLifted
    rw [restartField_eq_physical hr (by constructor <;> norm_num),
      restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
      hgrad, htraj, hzero]
    simp
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hzero := Chemotaxis.Paper2.resolverGradReal_one p (u (a + r))
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr (by constructor <;> norm_num),
        restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
        hgrad, htraj, hzero]
      simp
    · have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hvalue := solution_v_eq_resolver_pointwiseM hsol ht hyIoo
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
        restartChemGrad_eq_deriv hsol ha hh hahT hr hy, hgrad, htraj]
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hvalue]
      simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem restartLogisticM_eq_logisticLifted_restartTrajectoryM
    {p : CM2Params} {a h r y : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartLogisticM p a h u r y =
      logisticLifted p (classicalRestartTrajectoryM a h u r) y := by
  rw [restartLogisticM_eq_physical hr hy,
    classicalRestartTrajectoryM_eq hr]
  simp [logisticLifted, logisticLiftedM,
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalConjugateKernelOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalConjugateKernelOperator t f x =
      intervalConjugateKernelOperator t g x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalFullSemigroupOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The physical restart candidate is the faithful general-`m` conjugate map
evaluated on the clamped relative-time trajectory. -/
theorem semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (x : intervalDomainPoint) :
    semigroupRestartDuhamelM p a h u v r x.1 =
      intervalConjugateDuhamelMapM p (u a)
        (classicalRestartTrajectoryM a h u) r x := by
  unfold semigroupRestartDuhamelM restartChemDuhamelM
    restartLogisticDuhamelM intervalConjugateDuhamelMapM
  have hchem :
      (∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (restartFluxM p a h u v s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (chemFluxMLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalConjugateKernelOperator_congr_on_IccM
    intro y hy
    exact restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
      hsol ha hh hahT ⟨hs.1, hs.2.trans hr.2⟩ hy
  have hlog :
      (∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (restartLogisticM p a h u s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (logisticLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalFullSemigroupOperator_congr_on_IccM
    intro y hy
    exact restartLogisticM_eq_logisticLifted_restartTrajectoryM
      ⟨hs.1, hs.2.trans hr.2⟩ hy
  rw [hchem, hlog]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The a.e. physical restart identity upgrades to pointwise equality on the
closed interval. -/
theorem intervalDomainM_classical_bform_restart_pointwise
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr0 : 0 < r) (hrh : r ≤ h) :
    ∀ x : intervalDomainPoint,
      u (a + r) x =
        intervalConjugateDuhamelMapM p (u a)
          (classicalRestartTrajectoryM a h u) r x := by
  have hae := semigroupRestartDuhamelM_ae_eq_solution
    hsol ha hh hahT hr0 hrh
  rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hae
  have hcand := semigroupRestartDuhamelM_continuousOn_IccM
    hsol ha hh hahT hr0 hrh
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith
    · exact lt_of_le_of_lt (by linarith [hrh]) hahT
  have huslice : ContinuousOn (intervalDomainLift (u (a + r)))
      (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 (a + r) ht).1.1.continuousOn
  have heqOn : EqOn (semigroupRestartDuhamelM p a h u v r)
      (intervalDomainLift (u (a + r))) (Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae hcand huslice ?_
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro x
  have hx := heqOn x.2
  have hmap := semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    hsol ha hh hahT ⟨hr0.le, hrh⟩ x
  rw [hmap] at hx
  simpa [intervalDomainLift, x.2] using hx.symm
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The concrete initial sup-norm trace controls every point of a faithful
general-`m` classical slice. -/
theorem intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀b : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, |u t x - u₀ x| < ε := by
  obtain ⟨δtrace, hδtrace, hsmall⟩ := htrace.eventually_small hε
  refine ⟨min δtrace T, lt_min hδtrace hsol.T_pos, ?_⟩
  intro t ht htδ x
  have httrace : t < δtrace := htδ.trans_le (min_le_left _ _)
  have htT : t < T := htδ.trans_le (min_le_right _ _)
  have hbdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht, htT⟩) hu₀b
  have hsup : intervalDomainSupNorm (fun y => u t y - u₀ y) < ε := by
    simpa [intervalDomainM] using hsmall t ht httrace
  exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hsup
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.PDE
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupConeFloor_pos
    {uStar : ℝ} (huStar : 0 < uStar) :
    0 < intervalDomainMWeakSupConeFloor uStar := by
  simp [intervalDomainMWeakSupConeFloor]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupConeFloor_le_ceiling
    {uStar : ℝ} (huStar : 0 < uStar) :
    intervalDomainMWeakSupConeFloor uStar ≤
      intervalDomainMWeakSupConeCeiling uStar := by
  simp [intervalDomainMWeakSupConeFloor,
    intervalDomainMWeakSupConeCeiling]
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem intervalDomainMWeakSupChemLipschitzConstant_nonneg
    (p : CM2Params) {uStar : ℝ} (huStar : 0 < uStar) :
    0 ≤ intervalDomainMWeakSupChemLipschitzConstant p uStar := by
  exact chemFluxMLipschitzConstant_nonneg p
    (intervalDomainMWeakSupConeFloor_pos huStar)
    (intervalDomainMWeakSupConeFloor_le_ceiling huStar)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful fixed-tube contraction coefficient is monotone in time. -/
theorem intervalDomainMWeakSupContractionCoefficient_mono
    (p : CM2Params) {uStar CL T S : ℝ}
    (huStar : 0 < uStar) (hCL : 0 ≤ CL) (hTS : T ≤ S) :
    intervalDomainMWeakSupContractionCoefficient p uStar CL T ≤
      intervalDomainMWeakSupContractionCoefficient p uStar CL S := by
  have hCQ : 0 ≤ intervalDomainMWeakSupChemLipschitzConstant p uStar :=
    intervalDomainMWeakSupChemLipschitzConstant_nonneg p huStar
  have hsqrt : Real.sqrt T ≤ Real.sqrt S := Real.sqrt_le_sqrt hTS
  unfold intervalDomainMWeakSupContractionCoefficient
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hCQ
    apply mul_le_mul_of_nonneg_left _ heatGradientLinftyLinftyConstant_nonneg
    exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  · exact mul_le_mul_of_nonneg_right hTS hCL
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem const_chemoM_interior
    (p : CM2Params) (cu cv : ℝ)
    {x : intervalDomainPoint} (hx : x.1 ∈ Set.Ioo (0 : ℝ) 1) :
    intervalDomainChemotaxisDivM p (fun _ => cu) (fun _ => cv) x = 0 := by
  unfold intervalDomainChemotaxisDivM
  have hloc : (fun y : ℝ =>
      (intervalDomainLift (fun _ : intervalDomainPoint => cu) y) ^ p.m *
        deriv (intervalDomainLift (fun _ : intervalDomainPoint => cv)) y /
        (1 + intervalDomainLift (fun _ : intervalDomainPoint => cv) y) ^ p.β)
      =ᶠ[𝓝 x.1] (fun _ => 0) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [lift_const_deriv_interior cv hy]
    ring
  rw [hloc.deriv_eq]
  simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A spatially homogeneous Paper-3 equilibrium is a faithful general-`m`
classical solution on every positive finite horizon. -/
theorem intervalDomainM_const_equilibrium_classical
    (p : CM2Params) {uStar vStar T : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar) (hT : 0 < T) :
    IsPaper2ClassicalSolution intervalDomainM p T
      (fun (_ : ℝ) (_ : intervalDomainPoint) => uStar)
      (fun (_ : ℝ) (_ : intervalDomainPoint) => vStar) := by
  refine IsPaper2ClassicalSolution.of_components hT
    (const_classicalRegularity _ _ T) ?_ ?_ ?_ ?_ ?_
  · intro t x _ _
    exact heq.u_pos
  · intro t x _ _
    exact heq.v_nonneg
  · intro t x _ _ hx
    have hxi : x.1 ∈ Set.Ioo (0 : ℝ) 1 := hx
    change deriv (fun _ : ℝ => uStar) t =
      intervalDomainLaplacian (fun _ => uStar) x -
        p.χ₀ * intervalDomainChemotaxisDivM p
          (fun _ => uStar) (fun _ => vStar) x +
        uStar * (p.a - p.b * uStar ^ p.α)
    rw [const_lap_interior uStar hxi,
      const_chemoM_interior p uStar vStar hxi,
      heq.reaction_eq_zero]
    simp
  · intro t x _ _ hx
    have hxi : x.1 ∈ Set.Ioo (0 : ℝ) 1 := hx
    change (0 : ℝ) =
      intervalDomainLaplacian (fun _ => vStar) x -
        p.μ * vStar + p.ν * uStar ^ p.γ
    rw [const_lap_interior vStar hxi]
    linarith [heq.elliptic_relation]
  · intro t x _ _ hx
    have hxb : x.1 = 0 ∨ x.1 = 1 := hx
    exact ⟨intervalDomainNormalDeriv_const_endpoint_zero _ hxb,
      intervalDomainNormalDeriv_const_endpoint_zero _ hxb⟩
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.PDE
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {uStar vStar T CL delta H : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hT : 0 < T) (hCL : 0 < CL)
    (hCLlip : ∀ r s : ℝ,
      |r| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |s| ≤ intervalDomainMWeakSupConeCeiling uStar →
      |r * (p.a - p.b * r ^ p.α) -
        s * (p.a - p.b * s ^ p.α)| ≤ CL * |r - s|)
    (hcontract :
      intervalDomainMWeakSupContractionCoefficient p uStar CL T < 1 / 4)
    (hdelta : 0 < delta) (hdeltaStar : delta ≤ uStar / 16)
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hclose : SupCloseToConstant intervalDomainM u₀ uStar delta)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p H u v)
    (hHT : 5 * T / 4 < H)
    (htrace : InitialTrace intervalDomainM u₀ u) :
    Nonempty (IntervalDomainMWeakSupRestartWindowData
      p uStar T delta u) := by
  classical
  let c := intervalDomainMWeakSupConeFloor uStar
  let M := intervalDomainMWeakSupConeCeiling uStar
  let q := uStar / 2
  let K := intervalDomainMWeakSupContractionCoefficient p uStar CL T
  let d0 := 2 * delta
  let uc : ℝ → intervalDomainPoint → ℝ := fun _ _ => uStar
  let vc : ℝ → intervalDomainPoint → ℝ := fun _ _ => vStar
  have huStar : 0 < uStar := heq.u_pos
  have hc : 0 < c := by
    simpa [c] using intervalDomainMWeakSupConeFloor_pos huStar
  have hcM : c ≤ M := by
    simpa [c, M] using intervalDomainMWeakSupConeFloor_le_ceiling huStar
  have hM : 0 < M := hc.trans_le hcM
  have hq : 0 < q := by dsimp [q]; linarith
  have hK : 0 ≤ K := by
    dsimp [K, intervalDomainMWeakSupContractionCoefficient]
    exact add_nonneg
      (mul_nonneg (abs_nonneg _)
        (mul_nonneg
          (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg T)))
          (intervalDomainMWeakSupChemLipschitzConstant_nonneg p huStar)))
      (mul_nonneg hT.le hCL.le)
  have hKquarter : K < 1 / 4 := by simpa [K] using hcontract
  have hd0 : 0 ≤ d0 := by dsimp [d0]; linarith
  have hd0q : d0 ≤ q / 4 := by
    dsimp [d0, q]
    linarith
  have hd0Star : d0 ≤ uStar / 8 := by
    dsimp [d0]
    linarith
  have hu₀Bdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u₀ x|)) := by
    simpa [intervalDomainM] using hu₀.admissible.1
  obtain ⟨eta, heta, htraceEta⟩ :=
    intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
      hsol htrace hu₀Bdd hdelta
  let a := min (eta / 2) (T / 4)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min (by linarith) (by linarith)
  have haEta : a < eta := by
    have : a ≤ eta / 2 := min_le_left _ _
    linarith
  have haHalf : a < T / 2 := by
    have : a ≤ T / 4 := min_le_right _ _
    linarith
  have haQuarter : a ≤ T / 4 := min_le_right _ _
  have haTH : a + T < H := by
    calc
      a + T ≤ T / 4 + T := by linarith [haQuarter]
      _ = 5 * T / 4 := by ring
      _ < H := hHT
  have hconstSol : IsPaper2ClassicalSolution intervalDomainM p H uc vc := by
    simpa [uc, vc] using intervalDomainM_const_equilibrium_classical p heq
      (lt_trans (by linarith [hT]) hHT)
  let w : ℝ → intervalDomainPoint → ℝ :=
    classicalRestartTrajectoryM a T u
  have hwcontT : Chemotaxis.IntervalMildPicard.HasContinuousSlices T w := by
    simpa [w] using classicalRestartTrajectoryM_hasContinuousSlices
      hsol ha hT.le haTH
  have hwmeas : Chemotaxis.IntervalMildPicard.HasJointMeasurability w := by
    simpa [w] using classicalRestartTrajectoryM_hasJointMeasurability
      hsol ha hT.le haTH
  have hfield := restartField_continuous hsol ha hT.le haTH u (Or.inl rfl)
  have hsizeCont : Continuous (intervalDomainRestartSupDistance a T uStar u) :=
    intervalDomainRestartSupDistance_continuous hsol ha hT.le haTH
  have hsizePoint : ∀ r y, y ∈ Set.Icc (0 : ℝ) 1 →
      |restartField a T u r y - uStar| ≤
        intervalDomainRestartSupDistance a T uStar u r := by
    intro r y hy
    apply abs_restartField_sub_le_restartSupDistance
    · exact ((hfield.comp (continuous_const.prodMk continuous_id)).sub
          continuous_const).abs.continuousOn
    · exact hy
  have hu₀ConstBdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |(fun _ => uStar) x|)) :=
    ⟨|uStar|, by rintro _ ⟨x, rfl⟩; exact le_rfl⟩
  have hu₀DiffBdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u₀ x - uStar|)) :=
    bddAbove_range_abs_diff_of_bddAbove hu₀Bdd hu₀ConstBdd
  have hu₀Close : ∀ x : intervalDomainPoint, |u₀ x - uStar| < delta := by
    intro x
    have hsup : intervalDomainSupNorm (fun y => u₀ y - uStar) < delta := by
      simpa [SupCloseToConstant, intervalDomainM] using hclose
    exact (le_csSup hu₀DiffBdd ⟨x, rfl⟩).trans_lt hsup
  have huaTrace : ∀ x : intervalDomainPoint, |u a x - u₀ x| < delta :=
    htraceEta a ha haEta
  have huaClose : ∀ x : intervalDomainPoint, |u a x - uStar| ≤ d0 := by
    intro x
    dsimp [d0]
    calc
      |u a x - uStar| = |(u a x - u₀ x) + (u₀ x - uStar)| := by ring_nf
      _ ≤ |u a x - u₀ x| + |u₀ x - uStar| := abs_add_le _ _
      _ ≤ 2 * delta := by linarith [huaTrace x, hu₀Close x]
  have hsizeZero : intervalDomainRestartSupDistance a T uStar u 0 ≤ d0 := by
    unfold intervalDomainRestartSupDistance
    apply csSup_le
    · exact ⟨|restartField a T u 0 0 - uStar|,
        ⟨0, (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1), rfl⟩⟩
    · intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      change |restartField a T u 0 x - uStar| ≤ d0
      rw [restartField_eq_physical (by constructor <;> linarith [hT]) hx]
      simpa [intervalDomainLift, hx] using huaClose ⟨x, hx⟩
  have hdiffOnPrefix : ∀ R, 0 < R → R ≤ T →
      (∀ s, 0 ≤ s → s ≤ R →
        intervalDomainRestartSupDistance a T uStar u s ≤ q) →
      ∀ s, 0 ≤ s → s ≤ R → ∀ x : intervalDomainPoint,
        |u (a + s) x - uStar| ≤
          d0 / (1 - intervalDomainMWeakSupContractionCoefficient
            p uStar CL R) := by
    intro R hR hRT hprefix
    let KR := intervalDomainMWeakSupContractionCoefficient p uStar CL R
    have haRH : a + R < H := by linarith [hRT, haTH]
    have htargetDist : ∀ s, 0 < s → s ≤ R → ∀ x : intervalDomainPoint,
        |u (a + s) x - uStar| ≤ q := by
      intro s hs hsR x
      have hp := hsizePoint s x.1 x.2
      rw [restartField_eq_physical ⟨hs.le, hsR.trans hRT⟩ x.2] at hp
      simpa [intervalDomainLift, x.2] using
        hp.trans (hprefix s hs.le hsR)
    have hub : ∀ s, 0 < s → s ≤ R → ∀ x,
        |classicalRestartTrajectoryM a R u s x| ≤ M := by
      intro s hs hsR x
      rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsR⟩]
      calc
        |u (a + s) x| = |(u (a + s) x - uStar) + uStar| := by ring_nf
        _ ≤ |u (a + s) x - uStar| + |uStar| := abs_add_le _ _
        _ ≤ q + uStar := by
          rw [abs_of_pos huStar]
          exact add_le_add (htargetDist s hs hsR x) le_rfl
        _ = M := by
          dsimp [q, M, intervalDomainMWeakSupConeCeiling]
          ring
    have huf : ∀ s, 0 < s → s ≤ R → ∀ x,
        c ≤ classicalRestartTrajectoryM a R u s x := by
      intro s hs hsR x
      rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsR⟩]
      have hd := abs_le.mp (htargetDist s hs hsR x)
      dsimp [q, c, intervalDomainMWeakSupConeFloor] at hd ⊢
      linarith
    have hcb : ∀ s, 0 < s → s ≤ R → ∀ x,
        |classicalRestartTrajectoryM a R uc s x| ≤ M := by
      intro s hs hsR x
      simp [uc, classicalRestartTrajectoryM, abs_of_pos huStar]
      dsimp [M, intervalDomainMWeakSupConeCeiling]
      linarith
    have hcf : ∀ s, 0 < s → s ≤ R → ∀ x,
        c ≤ classicalRestartTrajectoryM a R uc s x := by
      intro s hs hsR x
      simp [uc, classicalRestartTrajectoryM]
      dsimp [c, intervalDomainMWeakSupConeFloor]
      linarith
    have hKRle : KR ≤ K := by
      exact intervalDomainMWeakSupContractionCoefficient_mono
        p huStar hCL.le hRT
    have hKRlt : KR < 1 := lt_of_le_of_lt hKRle
      (lt_trans hKquarter (by norm_num))
    have hrestart := intervalDomainM_classical_restart_diff_bound
      (hsol₁ := hsol) (hsol₂ := hconstSol)
      ha hR haRH haRH hc hcM hCL.le hCLlip
      hub huf hcb hcf hd0 huaClose
      (by
        simpa [KR, intervalDomainMWeakSupContractionCoefficient,
          intervalDomainMWeakSupChemLipschitzConstant, c, M] using hKRlt)
    intro s hs hsR x
    have h := hrestart s hs hsR x
    simpa [uc, KR, intervalDomainMWeakSupContractionCoefficient,
      intervalDomainMWeakSupChemLipschitzConstant, c, M] using h
  have himprove : ∀ R, 0 ≤ R → R ≤ T →
      (∀ s, 0 ≤ s → s ≤ R →
        intervalDomainRestartSupDistance a T uStar u s ≤ q) →
      ∀ s, 0 ≤ s → s ≤ R →
        intervalDomainRestartSupDistance a T uStar u s ≤ q / 2 := by
    intro R hR hRT hprefix s hs hsR
    by_cases hR0 : R = 0
    · have hs0 : s = 0 := by linarith
      subst s
      exact hsizeZero.trans (hd0q.trans (by linarith))
    have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    let KR := intervalDomainMWeakSupContractionCoefficient p uStar CL R
    have hKRle : KR ≤ K :=
      intervalDomainMWeakSupContractionCoefficient_mono
        p huStar hCL.le hRT
    have hKRquarter : KR < 1 / 4 := hKRle.trans_lt hKquarter
    have hden : 0 < 1 - KR := by linarith
    have hquot : d0 / (1 - KR) ≤ q / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [hd0q, hq]
    have hdiff := hdiffOnPrefix R hRpos hRT hprefix s hs hsR
    unfold intervalDomainRestartSupDistance
    apply csSup_le
    · exact ⟨|restartField a T u s 0 - uStar|, ⟨0, by norm_num, rfl⟩⟩
    · intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      change |restartField a T u s x - uStar| ≤ q / 2
      rw [restartField_eq_physical ⟨hs, hsR.trans hRT⟩ hx]
      have hb := (hdiff ⟨x, hx⟩).trans hquot
      simpa [intervalDomainLift, hx, KR] using hb
  have hsizeHalf : ∀ s, 0 ≤ s → s ≤ T →
      intervalDomainRestartSupDistance a T uStar u s ≤ q / 2 :=
    Chemotaxis.PDE.continuousPrefixBootstrap hsizeCont hT.le hq
      (hsizeZero.trans (hd0q.trans (by linarith))) himprove
  have hprefixFull : ∀ s, 0 ≤ s → s ≤ T →
      intervalDomainRestartSupDistance a T uStar u s ≤ q := by
    intro s hs hsT
    exact (hsizeHalf s hs hsT).trans (by linarith [hq])
  have hdiffFull := hdiffOnPrefix T hT le_rfl hprefixFull
  have hdenK : 0 < 1 - K := by linarith [hKquarter]
  have hquot4 : d0 / (1 - K) ≤ 4 * delta := by
    rw [div_le_iff₀ hdenK]
    dsimp [d0]
    nlinarith [hKquarter, hdelta]
  have hcloseWindow : ∀ r, 0 ≤ r → r ≤ T → ∀ x,
      |w r x - uStar| ≤ 4 * delta := by
    intro r hr hrT x
    rw [show w r = u (a + r) from by
      exact classicalRestartTrajectoryM_eq ⟨hr, hrT⟩]
    exact (hdiffFull r hr hrT x).trans (by simpa [K] using hquot4)
  have hweakBand : ∀ r, 0 ≤ r → r ≤ T → ∀ x,
      |w r x - uStar| ≤ q / 2 := by
    intro r hr hrT x
    have hp := hsizePoint r x.1 x.2
    rw [restartField_eq_physical ⟨hr, hrT⟩ x.2] at hp
    change |classicalRestartTrajectoryM a T u r x - uStar| ≤ q / 2
    rw [classicalRestartTrajectoryM_eq ⟨hr, hrT⟩]
    simpa [intervalDomainLift, x.2] using
      hp.trans (hsizeHalf r hr hrT)
  let D : ConjugateMildSolutionDataM p (u a) :=
    { T := T
      hT := hT
      M := M
      hM := hM
      c := c
      hc := hc
      u := w
      hmild := by
        intro r hr hrT x
        have hpoint := intervalDomainM_classical_bform_restart_pointwise
          hsol ha hT.le haTH hr hrT x
        have hw : w r x = u (a + r) x := by
          simpa [w] using congrFun (classicalRestartTrajectoryM_eq
            (a := a) (h := T) (u := u) ⟨hr.le, hrT⟩) x
        rw [hw]
        exact hpoint
      hbound := by
        intro r hr hrT x
        calc
          |w r x| = |(w r x - uStar) + uStar| := by ring_nf
          _ ≤ |w r x - uStar| + |uStar| := abs_add_le _ _
          _ ≤ q / 2 + uStar := by
            rw [abs_of_pos huStar]
            exact add_le_add (hweakBand r hr.le hrT x) le_rfl
          _ ≤ M := by
            dsimp [q, M, intervalDomainMWeakSupConeCeiling]
            linarith
      hfloor := by
        intro r hr hrT x
        have hb := abs_le.mp (hweakBand r hr.le hrT x)
        dsimp [q, c, intervalDomainMWeakSupConeFloor] at hb ⊢
        linarith
      hcont := hwcontT
      hmeas := hwmeas
      datum_bound := by
        intro x
        calc
          |u a x| = |(u a x - uStar) + uStar| := by ring_nf
          _ ≤ |u a x - uStar| + |uStar| := abs_add_le _ _
          _ ≤ d0 + uStar := by
            rw [abs_of_pos huStar]
            exact add_le_add (huaClose x) le_rfl
          _ ≤ M := by
            dsimp [M, intervalDomainMWeakSupConeCeiling]
            linarith [hd0Star] }
  exact ⟨{
    a := a
    a_pos := ha
    a_le_quarter := haQuarter
    a_lt_half := haHalf
    mild := D
    mild_T := rfl
    mild_M := rfl
    mild_c := rfl
    mild_u := rfl
    close := by simpa [D] using hcloseWindow
  }⟩
