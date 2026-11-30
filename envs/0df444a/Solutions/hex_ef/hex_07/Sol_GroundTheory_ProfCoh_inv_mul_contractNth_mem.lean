-- Prove2me | solution 1 for GroundTheory.ProfCoh.inv_mul_contractNth_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:59:32.54473+00:00
-- url     : https://prove2.me/submissions/d8ab0d60-e91c-4c1e-9096-15b61931f84e

import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_9b.hex_bb.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_EqZeroOfCohomologyInflThreeEqZero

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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A]
omit [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (V : Subgroup G) [V.Normal] (g g' : Fin (n + 1) → G)
    (h : ∀ i, (g i)⁻¹ * g' i ∈ V) (j : Fin (n + 1)) (i : Fin n) :
    (Fin.contractNth j (· * ·) g i)⁻¹ * Fin.contractNth j (· * ·) g' i ∈ V := by
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hij, Fin.contractNth_apply_of_lt _ _ _ _ hij]
    exact h _
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ hij, Fin.contractNth_apply_of_eq _ _ _ _ hij]
    have h1 := h (Fin.castSucc i)
    have h2 := h i.succ
    have h3 : (g i.succ)⁻¹ * ((g (Fin.castSucc i))⁻¹ * g' (Fin.castSucc i)) * g i.succ ∈ V := by
      have := ‹V.Normal›.conj_mem _ h1 (g i.succ)⁻¹
      rwa [inv_inv] at this
    have := mul_mem h3 h2
    convert this using 1
    group
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hij, Fin.contractNth_apply_of_gt _ _ _ _ hij]
    exact h _
end GroundTheory.ProfCoh
