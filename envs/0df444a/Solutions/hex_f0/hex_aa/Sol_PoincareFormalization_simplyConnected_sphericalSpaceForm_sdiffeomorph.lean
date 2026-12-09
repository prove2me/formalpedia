-- Prove2me | solution 1 for PoincareFormalization.simplyConnected_sphericalSpaceForm_sdiffeomorph
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-09T19:09:22.048322+00:00
-- url     : https://prove2.me/submissions/8fe38149-7aab-483c-bc18-3041ab16e7a9

import Definitions.hex_a0.hex_2d.Def_PoincareFormalization_SmoothSurgery
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A simply connected spherical space form is diffeomorphic to `S³`

Let `p : S³ → M` be the covering map of a spherical space form, with `M` simply connected.

* Lift `id_M` through `p` (`IsCoveringMap.existsUnique_continuousMap_lifts`; `M` is simply
  connected and, as a manifold, locally path connected) to a continuous section `s` with
  `s (p y₀) = y₀`.
* `s ∘ p` and `id` are lifts of `p` that agree at `y₀`; `S³` is connected, so `s ∘ p = id`
  (`IsCoveringMap.eq_of_comp_eq`). Hence `p` is a bijection with inverse `s`.
* `p` is smooth because it agrees with a local diffeomorphism near every point; `s` is smooth
  because near `p y` it agrees with the inverse of that local diffeomorphism.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Topology
open PoincareFormalization

theorem solution
    (M : SmoothThreeManifold) (h : IsSphericalSpaceForm M)
    [SimplyConnectedSpace M.Carrier] :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) := by
  obtain ⟨p, hp, hloc, -⟩ := h
  -- A manifold modelled on `ℝ³` is locally path connected.
  have : LocallyPathConnectedSpace M.Carrier := ChartedSpace.locallyPathConnectedSpace E3 M.Carrier
  obtain ⟨y₀⟩ : Nonempty S3 :=
    ((NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (3 + 1)))).2 zero_le_one).to_subtype
  -- A continuous section `s` of `p` with `s (p y₀) = y₀`.
  obtain ⟨s, ⟨hs0, hsp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts (ContinuousMap.id M.Carrier) (p y₀) y₀ rfl
  have hps : ∀ x, p (s x) = x := fun x => congrFun hsp x
  -- `S³` is connected (`dim ℝ⁴ = 4 > 1`).
  have : PreconnectedSpace S3 := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  -- `s ∘ p = id`, by uniqueness of lifts on the connected space `S³`.
  have hsp' : ∀ y, s (p y) = y := by
    have key := hp.eq_of_comp_eq (g₁ := fun y => s (p y)) (g₂ := id)
      (s.continuous.comp hp.continuous) continuous_id
      (by funext y; simp only [Function.comp_apply, id]; exact hps (p y)) y₀ hs0
    exact fun y => congrFun key y
  -- `p` is smooth.
  have hpsm : ContMDiff (𝓡 3) (𝓡 3) ∞ p := by
    intro y
    obtain ⟨e, hy, he, -, heq⟩ := hloc y
    have hn : e.source ∈ 𝓝 y := e.open_source.mem_nhds hy
    exact (he.contMDiffAt hn).congr_of_eventuallyEq (heq.eventuallyEq_of_mem hn)
  -- `s` is smooth: near `x` it agrees with the inverse of a local diffeomorphism.
  have hssm : ContMDiff (𝓡 3) (𝓡 3) ∞ s := by
    intro x
    obtain ⟨e, hy, -, he', heq⟩ := hloc (s x)
    have hx : x ∈ e.target := by
      have h1 : p (s x) = e (s x) := heq hy
      rw [hps x] at h1
      rw [h1]
      exact e.map_source hy
    have hEq : Set.EqOn s e.symm e.target := fun z hz => by
      have h2 : p (e.symm z) = z := by
        rw [heq (e.map_target hz), e.right_inv hz]
      calc s z = s (p (e.symm z)) := by rw [h2]
        _ = e.symm z := hsp' _
    have hn : e.target ∈ 𝓝 x := e.open_target.mem_nhds hx
    exact (he'.contMDiffAt hn).congr_of_eventuallyEq (hEq.eventuallyEq_of_mem hn)
  exact ⟨{ toFun := s, invFun := p, left_inv := hps, right_inv := hsp',
           contMDiff_toFun := hssm, contMDiff_invFun := hpsm }⟩
