-- Prove2me | solution 1 for GlobalTheory.ShFam.Spread.exists_affine_germs
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T11:41:55.840544+00:00
-- url     : https://prove2.me/submissions/6d6a7554-dba7-43b7-b29f-ba9128ae5f68

import Mathlib

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField Filter Topology
open scoped CategoryTheory.MonObj

theorem solution {X : Scheme.{0}} (y : X) {W : X.Opens} (hW : y ∈ W) {κ : Type} [Finite κ]
    (a : κ → X.presheaf.stalk y) : ∃ (U : X.Opens) (_ : IsAffineOpen U) (hy : y ∈ U) (s : κ → Γ(X, U)), U ≤ W ∧
      ∀ i, X.presheaf.germ U y hy (s i) = a i := by
  classical
  choose U hyU s hs using fun i => X.presheaf.exists_germ_eq (a i)
  have hmem : (W : Set X) ∩ ⋂ i, (U i : Set X) ∈ 𝓝 y :=
    inter_mem (W.isOpen.mem_nhds hW) (iInter_mem.2 fun i => (U i).isOpen.mem_nhds (hyU i))
  obtain ⟨t, ht, hto, hyt⟩ := mem_nhds_iff.1 hmem
  obtain ⟨V, hV, hyV, hVt⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens) (show y ∈ (⟨t, hto⟩ : X.Opens) from hyt)
  have hVU : ∀ i, V ≤ U i := fun i x hx => Set.mem_iInter.1 (ht (hVt hx)).2 i
  refine ⟨V, hV, hyV, fun i => X.presheaf.map (homOfLE (hVU i)).op (s i),
    fun x hx => (ht (hVt hx)).1, fun i => ?_⟩
  rw [TopCat.Presheaf.germ_res_apply]
  exact hs i
