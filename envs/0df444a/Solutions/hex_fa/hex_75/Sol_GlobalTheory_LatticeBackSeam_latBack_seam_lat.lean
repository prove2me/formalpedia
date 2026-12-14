-- Prove2me | solution 1 for GlobalTheory.LatticeBackSeam.latBack_seam_lat
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:09:03.842596+00:00
-- url     : https://prove2.me/submissions/beba619a-e457-40c1-a6d1-924585c5df57

import Mathlib
import Definitions.hex_d4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLatBack
import Definitions.hex_2b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatBackSeamLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.LatticeBackSeam

theorem solution : ∀ {D : Formalism.BasicNotions.D7} {X : Formalism.L2.Col.Fields} (s : Formalism.L2.Ker.Seam D X) {n : ℕ}
    (N : Submodule (NumberField.RingOfIntegers (Formalism.L2.Col.Fields.E X)) (Formalism.L2.Col.Sp (Formalism.L2.Col.Fields.E X) n)),
    GlobalTheory.TwU.latBack s (Formalism.L2.Ker.Seam.lat s N) = N := by
  intro D X s n N
  apply le_antisymm
  · intro x hx
    have hx' : GlobalTheory.TwU.seamVec s n x ∈ Formalism.L2.Ker.Seam.lat s N := hx
    have key : ∀ y ∈ Formalism.L2.Ker.Seam.lat s N,
        ∃ x' ∈ N, GlobalTheory.TwU.seamVec s n x' = y := by
      intro y hy
      unfold Formalism.L2.Ker.Seam.lat at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨x', hx', rfl⟩ := hy
        exact ⟨x', hx', rfl⟩
      | zero => exact ⟨0, N.zero_mem, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨b, hb, rfl⟩ := hz
        exact ⟨a + b, N.add_mem ha hb, map_add _ a b⟩
      | smul r y _ hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        refine ⟨(NumberField.RingOfIntegers.mapRingEquiv s.iE).symm r • a, N.smul_mem _ ha, ?_⟩
        rw [LinearMap.map_smulₛₗ]
        congr 1
        exact RingEquiv.apply_symm_apply _ r
    obtain ⟨x', hx'N, he⟩ := key _ hx'
    have hxx : x' = x := by
      funext i
      exact s.iE.injective (congrFun he i)
    rw [← hxx]
    exact hx'N
  · intro x hx
    exact Submodule.subset_span ⟨x, hx, rfl⟩
