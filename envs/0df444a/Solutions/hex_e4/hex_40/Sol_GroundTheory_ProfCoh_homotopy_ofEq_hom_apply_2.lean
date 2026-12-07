-- Prove2me | solution 2 for GroundTheory.ProfCoh.homotopy_ofEq_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:38:32.871745+00:00
-- url     : https://prove2.me/submissions/039b46ca-250e-4de6-a942-26a52be7b8d5

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_55.hex_a2.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
noncomputable section
variable {k G G' : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {ι ι' : Type u} {H : ι → Type u}
  {H' : ι' → Type u} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
  [∀ j, Group (H' j)] [∀ j, TopologicalSpace (H' j)] [∀ j, IsTopologicalGroup (H' j)]
  (φ : ∀ i, H i →ₜ* G) (φ' : ∀ j, H' j →ₜ* G') (θ : G ≃ₜ* G') (e : ι ≃ ι') (ψ : ∀ i, H i ≃ₜ* H' (e i))
  (hcomm : ∀ i h, θ (φ i h) = φ' (e i) (ψ i h))
omit [IsTopologicalGroup G] [IsTopologicalGroup G']
theorem solution {C D : CochainComplex (ModuleCat.{u} k) ℕ} {f g : C ⟶ D} (h : f = g) (i j : ℕ)
    (x : C.X i) : ((Homotopy.ofEq h).hom i j).hom x = 0 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
