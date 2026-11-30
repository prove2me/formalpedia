-- Prove2me | solution 1 for P2M_GroundTheory_Variant__N1_exists_ne_zero_smul_mem_cd7e1c9bb8a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:40:55.877351+00:00
-- url     : https://prove2.me/submissions/74cb03ab-9f83-42d1-a8d4-e0f017da7711

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_c6.hex_0c.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1
open NumberField
namespace GroundTheory.Variant₂.N1
theorem _root_.solution {K : Type} [Field K] [NumberField K] {i : ℕ}
    (L : Submodule (RingOfIntegers K) (Fin i → K))
    (hL : Submodule.span K (L : Set (Fin i → K)) = ⊤) (v : Fin i → K) :
    ∃ d : RingOfIntegers K, d ≠ 0 ∧ d • v ∈ L := by
  let T : Submodule K (Fin i → K) :=
    { carrier := {v | ∃ d : RingOfIntegers K, d ≠ 0 ∧ d • v ∈ L}
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨d₁, h₁, ha⟩ ⟨d₂, h₂, hb⟩
        refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
        rw [smul_add]
        refine L.add_mem ?_ ?_
        · rw [mul_comm, mul_smul]; exact L.smul_mem _ ha
        · rw [mul_smul]; exact L.smul_mem _ hb
      smul_mem' := by
        rintro c v ⟨d, hd, hv⟩
        obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (RingOfIntegers K)) c
        refine ⟨(b : RingOfIntegers K) * d, mul_ne_zero (nonZeroDivisors.coe_ne_zero b) hd, ?_⟩
        have key : ((b : RingOfIntegers K) * d) • (c • v) = a • (d • v) := by
          rw [← algebraMap_smul K ((b : RingOfIntegers K) * d) (c • v), ← algebraMap_smul K a (d • v),
            ← algebraMap_smul K d v, smul_smul, smul_smul]
          congr 1
          simp only [map_mul] at hab ⊢
          rw [← hab]
          ring
        rw [key]
        exact L.smul_mem _ hv }
  have hT : Submodule.span K (L : Set (Fin i → K)) ≤ T :=
    Submodule.span_le.2 fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩
  rw [hL] at hT
  exact hT Submodule.mem_top
end GroundTheory.Variant₂.N1
