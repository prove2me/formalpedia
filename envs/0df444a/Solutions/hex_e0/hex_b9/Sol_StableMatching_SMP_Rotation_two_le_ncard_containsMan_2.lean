-- Prove2me | solution 2 for StableMatching.SMP.Rotation.two_le_ncard_containsMan
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:54:25.066127+00:00
-- url     : https://prove2.me/submissions/833104d1-a7c6-46a7-84d3-4dcf74e977ef

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Irreducible
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

namespace ExposedRotation

end ExposedRotation

namespace ExposedRotationQuotient

end ExposedRotationQuotient

end Rotation

end SMP

end StableMatching

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.Rotation


theorem solution {smp : SMP n} (ρ : Rotation smp) :
    2 ≤ ({m : smp.Man | ρ.ContainsMan m} : Set smp.Man).ncard := by
  obtain ⟨q, hq⟩ := ExposedRotationQuotient.toRotation_surjective ρ
  revert hq
  refine Quotient.inductionOn q ?_
  intro τ hτ
  have hMem (i : Fin τ.k) : ρ.ContainsMan (τ.man i) := by
    rw [← hτ]
    exact ⟨τ.woman i, (τ.toSMEdge_isChangedPair_iff _ _).mpr ⟨i, rfl, rfl⟩⟩
  let i : Fin τ.k := ⟨0, by have := τ.hk; omega⟩
  let j : Fin τ.k := ⟨1, τ.hk⟩
  have hij : τ.man i ≠ τ.man j := fun h =>
    Nat.zero_ne_one (congrArg Fin.val (τ.man_injective h))
  have hPair : {τ.man i, τ.man j} ⊆ {m : smp.Man | ρ.ContainsMan m} := by
    intro m hm
    rcases Set.mem_insert_iff.mp hm with rfl | hm
    · exact hMem i
    · rw [Set.mem_singleton_iff.mp hm]
      exact hMem j
  simpa only [Set.ncard_pair hij] using Set.ncard_le_ncard hPair
