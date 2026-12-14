-- Prove2me | solution 1 for PoincareFormalization.compactSpace_of_homotopyEquiv_sphere
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-14T03:51:56.959302+00:00
-- url     : https://prove2.me/submissions/c4ea1799-e261-4084-bf8a-e9efd017cb75
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.ZMod.Basic
import Theorems.hex_14.hex_69.Thm_Hatcher_Singular_sphere_homology
import Theorems.hex_b8.hex_93.Thm_PoincareFormalization_isZero_singularHomology_ulift_iff
import Theorems.hex_e9.hex_fc.Thm_PoincareFormalization_isZero_top_homology_of_noncompact_manifold

set_option autoImplicit false

open scoped ContinuousMap
open CategoryTheory Limits AlgebraicTopology

namespace CompactOfHomotopyEquivSphere

section ConnectedHomotopy

lemma connectedSpace_of_homotopyEquiv {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
    (e : X ≃ₕ Y) : ConnectedSpace X := by
  have hne : Nonempty X :=
    let ⟨y₀⟩ := (inferInstance : Nonempty Y)
    ⟨e.invFun y₀⟩
  have hpre : PreconnectedSpace X := by
    refine ⟨fun u v hu hv huv hnu hnv => ?_⟩
    by_contra hdisj
    have huv_empty : ∀ x : X, ¬ (x ∈ u ∧ x ∈ v) := fun x h =>
      hdisj ⟨x, Set.mem_univ x, h⟩
    obtain ⟨H⟩ := e.left_inv
    have htrans : ∀ x : X,
        (x ∈ u → e.invFun (e.toFun x) ∈ u) ∧ (x ∈ v → e.invFun (e.toFun x) ∈ v) := by
      intro x
      let γ : unitInterval → X := fun t => H (t, x)
      have hγ : Continuous γ := H.continuous.comp (continuous_id.prodMk continuous_const)
      have h0 : γ 0 = e.invFun (e.toFun x) := H.apply_zero x
      have h1 : γ 1 = x := H.apply_one x
      have hcov : (Set.univ : Set unitInterval) ⊆ γ ⁻¹' u ∪ γ ⁻¹' v := fun t _ =>
        huv (Set.mem_univ (γ t))
      have hnot_both : ¬ ((Set.univ ∩ γ ⁻¹' u).Nonempty ∧ (Set.univ ∩ γ ⁻¹' v).Nonempty) := by
        rintro ⟨ h1u, h1v ⟩
        obtain ⟨t, -, htu, htv⟩ :=
          PreconnectedSpace.isPreconnected_univ (γ ⁻¹' u) (γ ⁻¹' v)
            (hu.preimage hγ) (hv.preimage hγ) hcov h1u h1v
        exact huv_empty (γ t) ⟨htu, htv⟩
      constructor
      · intro hxu
        have h1mem : (Set.univ ∩ γ ⁻¹' u).Nonempty := ⟨1, Set.mem_univ 1, by simpa [h1] using hxu⟩
        rcases huv (Set.mem_univ (γ 0)) with h0u | h0v
        · simpa [h0] using h0u
        · exact False.elim (hnot_both ⟨h1mem, ⟨0, Set.mem_univ 0, h0v⟩⟩)
      · intro hxv
        have h1mem : (Set.univ ∩ γ ⁻¹' v).Nonempty := ⟨1, Set.mem_univ 1, by simpa [h1] using hxv⟩
        rcases huv (Set.mem_univ (γ 0)) with h0u | h0v
        · exact False.elim (hnot_both ⟨⟨0, Set.mem_univ 0, h0u⟩, h1mem⟩)
        · simpa [h0] using h0v
    let u' : Set Y := e.invFun ⁻¹' u
    let v' : Set Y := e.invFun ⁻¹' v
    obtain ⟨x₁, -, hx₁⟩ := hnu
    obtain ⟨x₂, -, hx₂⟩ := hnv
    have hnu' : (Set.univ ∩ u').Nonempty :=
      ⟨e.toFun x₁, Set.mem_univ _, (htrans x₁).1 hx₁⟩
    have hnv' : (Set.univ ∩ v').Nonempty :=
      ⟨e.toFun x₂, Set.mem_univ _, (htrans x₂).2 hx₂⟩
    have hcov' : (Set.univ : Set Y) ⊆ u' ∪ v' := fun y _ =>
      huv (Set.mem_univ (e.invFun y))
    obtain ⟨y, -, hyu, hyv⟩ :=
      PreconnectedSpace.isPreconnected_univ u' v'
        (hu.preimage e.invFun.continuous) (hv.preimage e.invFun.continuous) hcov' hnu' hnv'
    exact huv_empty (e.invFun y) ⟨hyu, hyv⟩
  exact { toPreconnectedSpace := hpre, toNonempty := hne }

end ConnectedHomotopy

section HomologyEquiv

universe u

noncomputable abbrev H_u (R : Type u) [Ring R] (k : ℕ) (X : Type u) [TopologicalSpace X] :
    ModuleCat.{u} R :=
  ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj (TopCat.of X)

noncomputable abbrev Hmap_u (R : Type u) [Ring R] (k : ℕ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    H_u R k X ⟶ H_u R k Y :=
  ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map (TopCat.ofHom f)

lemma Hmap_u_congr (R : Type u) [Ring R] (k : ℕ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) : Hmap_u R k f = Hmap_u R k g := by
  obtain ⟨F⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) F (ModuleCat.of R R) k

noncomputable def homologyIsoOfHomotopyEquiv (R : Type u) [Ring R] (k : ℕ)
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    H_u R k X ≅ H_u R k Y where
  hom := Hmap_u R k e.toFun
  inv := Hmap_u R k e.invFun
  hom_inv_id := by
    change ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
        (TopCat.ofHom e.toFun) ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
        (TopCat.ofHom e.invFun) = 𝟙 _
    rw [← Functor.map_comp]
    change Hmap_u R k (e.invFun.comp e.toFun) = _
    rw [Hmap_u_congr R k e.left_inv]
    exact CategoryTheory.Functor.map_id _ (TopCat.of X)
  inv_hom_id := by
    change ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
        (TopCat.ofHom e.invFun) ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
        (TopCat.ofHom e.toFun) = 𝟙 _
    rw [← Functor.map_comp]
    change Hmap_u R k (e.toFun.comp e.invFun) = _
    rw [Hmap_u_congr R k e.right_inv]
    exact CategoryTheory.Functor.map_id _ (TopCat.of Y)

end HomologyEquiv

end CompactOfHomotopyEquivSphere

theorem solution.{u} (n : ℕ) (hn : 1 ≤ n)
    (M : Type u) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (e : M ≃ₕ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    CompactSpace M := by
  let Sn : Type := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hn
  have hneSn : Nonempty Sn :=
    ((NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 1)))).2 zero_le_one).to_subtype
  have hpreSn : PreconnectedSpace Sn :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1)
  have hconnSn : ConnectedSpace Sn :=
    { toPreconnectedSpace := hpreSn, toNonempty := hneSn }
  have hconnM : ConnectedSpace M :=
    CompactOfHomotopyEquivSphere.connectedSpace_of_homotopyEquiv e
  -- From `Hatcher.Singular.sphere_homology`, `H_n(S^n; ZMod 2) ≅ ZMod 2` is non-zero.
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  obtain ⟨isoSph⟩ := (Hatcher.Singular.sphere_homology (ZMod 2) n).2.1 hn0
  have hNotZeroMod : ¬ IsZero (ModuleCat.of (ZMod 2) (ZMod 2)) := by
    intro hz
    have hsub : Subsingleton (ZMod 2) := (ModuleCat.isZero_iff_subsingleton).mp hz
    exact absurd (Subsingleton.elim (1 : ZMod 2) (0 : ZMod 2)) one_ne_zero
  have hNotZeroSph0 : ¬ IsZero (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of Sn)) := fun hz =>
    hNotZeroMod (IsZero.of_iso hz isoSph.symm)
  have hNotZeroSphU :
      ¬ IsZero (CompactOfHomotopyEquivSphere.H_u.{u} (ULift.{u} (ZMod 2)) n (ULift.{u} Sn)) := by
    rw [PoincareFormalization.isZero_singularHomology_ulift_iff.{u} (ZMod 2) n hn Sn]
    exact hNotZeroSph0
  -- Transport non-vanishing across `M ≃ₕ S^n ≃ₜ ULift.{u} S^n`.
  let eU : M ≃ₕ ULift.{u} Sn :=
    e.trans (Homeomorph.ulift (X := Sn)).symm.toHomotopyEquiv
  let isoM := CompactOfHomotopyEquivSphere.homologyIsoOfHomotopyEquiv.{u}
    (ULift.{u} (ZMod 2)) n eU
  have hNotZeroM :
      ¬ IsZero (CompactOfHomotopyEquivSphere.H_u.{u} (ULift.{u} (ZMod 2)) n M) := fun hz =>
    hNotZeroSphU (IsZero.of_iso hz isoM.symm)
  -- Conclude `CompactSpace M` by contrapositive of Hatcher Proposition 3.29.
  by_contra hnc
  exact hNotZeroM
    (PoincareFormalization.isZero_top_homology_of_noncompact_manifold.{u}
      (ULift.{u} (ZMod 2)) n hn M hnc)
