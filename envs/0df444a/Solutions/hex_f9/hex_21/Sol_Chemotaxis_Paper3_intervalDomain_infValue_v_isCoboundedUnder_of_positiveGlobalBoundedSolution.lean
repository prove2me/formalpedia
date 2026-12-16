-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_infValue_v_isCoboundedUnder_of_positiveGlobalBoundedSolution
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:20.267766+00:00
-- url     : https://prove2.me/submissions/8ca1d973-01b3-4eae-9d0c-aa3d58252360

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_d1.hex_6d.Def_Chemotaxis_Paper2_IntervalDomainL2UDifferenceEnergy
import Mathlib
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma IsPaper2GlobalClassicalSolution.classical
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {p : CM2Params} {T : ℝ}
    {u v : ℝ → D.Point → ℝ}
    (h : IsPaper2GlobalClassicalSolution D p u v) (hT : 0 < T) :
    IsPaper2ClassicalSolution D p T u v :=
  h T hT
end
end Chemotaxis.Paper2
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology BigOperators
namespace Chemotaxis.Paper2
noncomputable section
/-- **Single-slice pointwise lift bound by the sup-norm.**  For a classical solution
`u` at an interior time `τ`, `|lift (u τ) y| ≤ supNorm (u τ)` for every `y ∈ [0,1]`:
the lift is continuous on the compact `[0,1]`, so its range of absolute values is
`BddAbove` and the `sSup` defining `supNorm` is a genuine upper bound. -/
theorem abs_lift_le_supNorm
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u τ) y| ≤ intervalDomainSupNorm (u τ) := by
  classical
  have hcont : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    solution_lift_continuousOn_Icc hsol hτ
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u τ x|)) := by
    have hcompact : IsCompact (Set.Icc (0:ℝ) 1) := isCompact_Icc
    obtain ⟨B, hB⟩ := (hcompact.image_of_continuousOn (hcont.abs)).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hBx := hB ⟨x.1, x.2, rfl⟩
    have hlift : intervalDomainLift (u τ) x.1 = u τ x :=
      intervalDomainLift_coe_apply (u τ) x
    simpa only [hlift] using hBx
  have hle : |u τ ⟨y, hy⟩| ≤ intervalDomainSupNorm (u τ) :=
    le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
  have hlift : intervalDomainLift (u τ) y = u τ ⟨y, hy⟩ := by
    simp [intervalDomainLift, hy]
  rw [hlift]; exact hle
end
end Chemotaxis.Paper2
end

open Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis
open Chemotaxis.Paper3

theorem solution
    {p : CM2Params} {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : PositiveGlobalBoundedSolution intervalDomain p u v) :
    IsCoboundedUnder GE.ge atTop
      (fun t => intervalDomain.infValue (v t)) := by
  rcases hsol.bounded with ⟨M, hM⟩
  set M0 : ℝ := max M 0
  set B : ℝ := p.ν * M0 ^ p.γ
  have hceil :
      ∀ᶠ t in atTop, intervalDomain.infValue (v t) ≤ B / p.μ := by
    filter_upwards [hM, eventually_ge_atTop (1 : ℝ)] with t hMt ht1
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hTpos : 0 < t + 1 := by linarith
    have hclass := hsol.classical.classical (T := t + 1) hTpos
    have htmem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htpos, by linarith⟩
    obtain ⟨h3, _, _, h6, h7, _, _⟩ := hclass.regularity
    have hv_c2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Set.Ioo (0 : ℝ) 1) :=
      (h3 t htmem).2
    have hv_cont : ContinuousOn (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) :=
      (h7 t htmem).2.1.continuousOn
    have hNeu0 : Tendsto (deriv (intervalDomainLift (v t)))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := (h6 t htmem).2.1
    have hNeu1 : Tendsto (deriv (intervalDomainLift (v t)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := (h6 t htmem).2.2
    have hd1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (intervalDomainLift (v t)) y := by
      intro y hy
      exact (hv_c2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioo.mem_nhds hy)
    have hd2 : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
      intro y hy
      exact ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hv_c2 hy).2).differentiableAt
    have hPDE : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv (intervalDomainLift (v t))) y =
          p.μ * intervalDomainLift (v t) y -
            p.ν * (intervalDomainLift (u t) y) ^ p.γ := by
      intro y hy
      let xy : intervalDomain.Point := ⟨y, Set.Ioo_subset_Icc_self hy⟩
      have hpv := hclass.pde_v htpos (by linarith : t < t + 1) (x := xy) hy
      have hlap : intervalDomain.laplacian (v t) xy =
          deriv (deriv (intervalDomainLift (v t))) y := rfl
      have hv_eq : intervalDomainLift (v t) y = v t xy :=
        intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
      have hu_eq : intervalDomainLift (u t) y = u t xy :=
        intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
      rw [hlap, ← hv_eq, ← hu_eq] at hpv
      linarith [hpv]
    have hSrc : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        |p.ν * (intervalDomainLift (u t) y) ^ p.γ| ≤ B := by
      intro y hy
      let xy : intervalDomain.Point := ⟨y, Set.Ioo_subset_Icc_self hy⟩
      have hu_eq : intervalDomainLift (u t) y = u t xy :=
        intervalDomainLift_apply_of_mem _ (Set.Ioo_subset_Icc_self hy)
      have hu_nn : 0 ≤ intervalDomainLift (u t) y := by
        rw [hu_eq]
        exact (hclass.u_pos_prime htpos (by linarith : t < t + 1) (x := xy)).le
      have habsM : |intervalDomainLift (u t) y| ≤ M :=
        (abs_lift_le_supNorm hclass htmem (Set.Ioo_subset_Icc_self hy)).trans hMt
      have hu_le : intervalDomainLift (u t) y ≤ M0 :=
        (le_trans (le_abs_self _) habsM).trans (le_max_left _ _)
      have hpow : (intervalDomainLift (u t) y) ^ p.γ ≤ M0 ^ p.γ :=
        Real.rpow_le_rpow hu_nn hu_le p.hγ.le
      have hnn : 0 ≤ p.ν * (intervalDomainLift (u t) y) ^ p.γ :=
        mul_nonneg p.hν.le (Real.rpow_nonneg hu_nn _)
      simpa [B, abs_of_nonneg hnn] using
        mul_le_mul_of_nonneg_left hpow p.hν.le
    have hv_bound := elliptic_sup_bound (w := intervalDomainLift (v t))
      (Src := fun y => p.ν * (intervalDomainLift (u t) y) ^ p.γ)
      (μ := p.μ) (B := B) p.hμ hv_cont hd1 hd2 hPDE hSrc hNeu0 hNeu1
    let x0 : intervalDomain.Point := ⟨0, by exact ⟨le_rfl, by norm_num⟩⟩
    have hv0 : v t x0 ≤ B / p.μ := by
      have hv0_lift : intervalDomainLift (v t) 0 = v t x0 := by
        exact intervalDomainLift_apply_of_mem (v t) ⟨le_rfl, by norm_num⟩
      simpa [hv0_lift] using hv_bound 0 (by exact ⟨le_rfl, by norm_num⟩)
    change sInf (Set.range (v t)) ≤ B / p.μ
    have hbdd : BddBelow (Set.range (v t)) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, rfl⟩
      exact hclass.v_nonneg htpos (by linarith : t < t + 1) (x := x)
    exact (csInf_le hbdd ⟨x0, rfl⟩).trans hv0
  exact isCoboundedUnder_ge_of_eventually_le atTop hceil
