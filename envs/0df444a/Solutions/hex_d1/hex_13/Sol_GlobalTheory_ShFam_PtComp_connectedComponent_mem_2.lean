-- Prove2me | solution 2 for GlobalTheory.ShFam.PtComp.connectedComponent_mem
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:27:08.975861+00:00
-- url     : https://prove2.me/submissions/0d7f702e-d13f-47cc-b7f1-c45dbea604de

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_f1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSmulOfPreservesFrameOrbits
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_68.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageConnectedComponentMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.PtComp
theorem _root_.solution {X : Type} [TopologicalSpace X] (hfin : (irreducibleComponents X).Finite)
    (hd : ∀ Z ∈ irreducibleComponents X, ∀ Z' ∈ irreducibleComponents X, Z ≠ Z' → Disjoint Z Z') (z : X) :
    connectedComponent z ∈ irreducibleComponents X ∧ IsOpen (connectedComponent z) := by
  obtain ⟨Z, hZ, hzZ⟩ : ∃ Z ∈ irreducibleComponents X, z ∈ Z := by
    obtain ⟨Z, hZ, h⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {z} isIrreducible_singleton
    exact ⟨Z, hZ, h (Set.mem_singleton z)⟩
  have hopen : IsOpen Z := by
    have e : Zᶜ = ⋃ W ∈ (irreducibleComponents X) \ {Z}, W := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_diff, Set.mem_singleton_iff, exists_prop]
      constructor
      · intro hx
        obtain ⟨W, hW, hxW⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
        exact ⟨W, ⟨hW, fun h => hx (h ▸ hxW (Set.mem_singleton x))⟩, hxW (Set.mem_singleton x)⟩
      · rintro ⟨W, ⟨hW, hne⟩, hxW⟩ hxZ
        exact Set.disjoint_left.mp (hd W hW Z hZ hne) hxW hxZ
    rw [← isClosed_compl_iff, e]
    exact (hfin.subset Set.diff_subset).isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hclo : IsClopen Z := ⟨isClosed_of_mem_irreducibleComponents Z hZ, hopen⟩
  have hirr : IsIrreducible Z := hZ.1
  have e2 : connectedComponent z = Z :=
    (hclo.connectedComponent_subset hzZ).antisymm (hirr.2.isPreconnected.subset_connectedComponent hzZ)
  rw [e2]; exact ⟨hZ, hopen⟩
