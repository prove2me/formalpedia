-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T08:56:01.267922+00:00
-- url     : https://prove2.me/submissions/45120159-0e5e-457c-9eba-4ca9d2335a74

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence
import Theorems.hex_70.hex_64.Thm_JHolomorphic_exists_subseq_tendstoLocallyUniformlyOn_iteratedFDeriv
import Theorems.hex_ea.hex_13.Thm_FiniteEnergyPlane_hasFDerivWithinAt_of_tendstoUniformlyOn_convex
import Theorems.hex_82.hex_54.Thm_FiniteEnergyPlane_exists_tendstoUniformlyOn_of_norm_fderivWithin_le
import Mathlib.Analysis.Calculus.TangentCone.Real



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

set_option maxHeartbeats 1000000 in
theorem exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_aux
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (f : ℕ → X → Y)
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) s)
    (hb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v s ∧
      ∀ K ⊆ s, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  have hU : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs hs'
  have hlt : ∀ m : ℕ, ((m : ℕ∞) : WithTop ℕ∞) < ∞ := fun m => by exact_mod_cast ENat.coe_lt_top m
  have heq : ∀ (h : X → Y) (m : ℕ), ∀ x ∈ interior s,
      iteratedFDerivWithin ℝ m h s x = iteratedFDeriv ℝ m h x := by
    intro h m x hx
    rw [← iteratedFDerivWithin_inter_open isOpen_interior hx, inter_eq_right.2 interior_subset]
    exact iteratedFDerivWithin_of_isOpen m isOpen_interior hx
  -- locally uniform convergence on the interior
  obtain ⟨φ, hφ, g', hg'⟩ := JHolomorphic.exists_subseq_tendstoLocallyUniformlyOn_iteratedFDeriv
    isOpen_interior f (fun ν => (hf ν).mono interior_subset) (fun K hK hKc m => by
      obtain ⟨M, hM⟩ := hb K (hK.trans interior_subset) hKc m
      exact ⟨M, fun ν x hx => by rw [← heq _ _ x (hK hx)]; exact hM ν x hx⟩)
  -- uniform convergence on every compact subset of `s`, for each order
  have hm : ∀ m : ℕ, ∃ b : X → ContinuousMultilinearMap ℝ (fun _ : Fin m => X) Y,
      ∀ K ⊆ s, IsCompact K →
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s) b atTop K := by
    intro m
    refine exists_tendstoUniformlyOn_of_norm_fderivWithin_le hs hs'
      (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
      (fun ν x => fderivWithin ℝ (iteratedFDerivWithin ℝ m (f (φ ν)) s) s x) ?_ ?_ ?_
    · intro ν x hx
      exact ((hf (φ ν)).differentiableOn_iteratedFDerivWithin (hlt m) hU x hx).hasFDerivWithinAt
    · intro K hK hKc
      obtain ⟨M, hM⟩ := hb K hK hKc (m + 1)
      exact ⟨M, fun ν x hx => by rw [norm_fderivWithin_iteratedFDerivWithin]; exact hM _ x hx⟩
    · intro K hK hKc
      have h1 := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_interior).1 (hg' m)) K hK
        hKc
      have h2 : TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s) (g' m) atTop K :=
        h1.congr (Eventually.of_forall fun ν x hx => (heq _ _ x (hK hx)).symm)
      exact h2.uniformCauchySeqOn
  choose g hg using hm
  -- the limit of the first derivatives is the derivative of the limit
  have hpt : ∀ m : ℕ, ∀ x ∈ s, Tendsto (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s x) atTop
      (𝓝 (g m x)) := fun m x hx =>
    (hg m {x} (by simpa using hx) isCompact_singleton).tendsto_at (mem_singleton x)
  have hder : ∀ m : ℕ, ∀ x ∈ s, HasFDerivWithinAt (g m) (g (m + 1) x).curryLeft s x := by
    intro m
    set e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => X) Y
    refine (hasFDerivWithinAt_of_tendstoUniformlyOn_convex hs
      (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
      (fun ν x => (iteratedFDerivWithin ℝ (m + 1) (f (φ ν)) s x).curryLeft) ?_ ?_ (g m)
      (fun x => (g (m + 1) x).curryLeft) (hpt m) ?_).2
    · intro ν x hx
      exact ((hf (φ ν)).ftaylorSeriesWithin hU).fderivWithin m (hlt m) x hx
    · intro ν
      have hc := (hf (φ ν)).continuousOn_iteratedFDerivWithin (m := m + 1) (le_of_lt (hlt (m + 1))) hU
      exact e.continuous.comp_continuousOn hc
    · intro K hK hKc
      exact e.isometry.uniformContinuous.comp_tendstoUniformlyOn (hg (m + 1) K hK hKc)
  -- the Taylor series of the limit
  set v : X → Y := fun x => (g 0 x).curry0 with hv
  have hTay : HasFTaylorSeriesUpToOn ∞ v (fun x m => g m x) s := by
    refine ⟨fun x _ => rfl, fun m _ x hx => hder m x hx, fun m _ x hx => ?_⟩
    exact (hder m x hx).continuousWithinAt
  have hvs : ContDiffOn ℝ ∞ v s := hTay.contDiffOn
  refine ⟨φ, hφ, v, hvs, fun K hK hKc m => ?_⟩
  refine (hg m K hK hKc).congr_right fun x hx => ?_
  exact hTay.eq_iteratedFDerivWithin_of_uniqueDiffOn (le_of_lt (hlt m)) hU (hK hx)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem solution
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (f : ℕ → X → Y)
    (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) s)
    (hb : ∀ K ⊆ s, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ ν, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v s ∧
      ∀ K ⊆ s, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K :=
  exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_aux hs hs' f hf hb
