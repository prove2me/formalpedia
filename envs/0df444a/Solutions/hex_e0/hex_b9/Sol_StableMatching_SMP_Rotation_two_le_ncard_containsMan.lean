-- Prove2me | solution 1 for StableMatching.SMP.Rotation.two_le_ncard_containsMan
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:22:17.688878+00:00
-- url     : https://prove2.me/submissions/767f8022-1200-41e6-92a0-862fec5e356d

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



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.Rotation


theorem solution {smp : SMP n} (ρ : Rotation smp) :
    2 ≤ ({m : smp.Man | ρ.ContainsMan m} : Set smp.Man).ncard := by
  induction ρ using Quotient.inductionOn with
  | _ e =>
  have hne := e.ne
  have hex : ∃ m, e.source.matching.partnerOfMan m ≠ e.target.matching.partnerOfMan m := by
    by_contra hcon
    push_neg at hcon
    exact hne (StableMatching.ext_partnerOfMan hcon)
  obtain ⟨m, hm⟩ := hex
  have hS : ({m : smp.Man | (SMEdge.toRotation e).ContainsMan m} : Set smp.Man) =
      {m | e.source.matching.partnerOfMan m ≠ e.target.matching.partnerOfMan m} := by
    ext x; simp
  change 2 ≤ ({m : smp.Man | (SMEdge.toRotation e).ContainsMan m} : Set smp.Man).ncard
  rw [hS]
  by_contra hlt
  push_neg at hlt
  have hfin : ({m | e.source.matching.partnerOfMan m ≠ e.target.matching.partnerOfMan m} : Set smp.Man).Finite :=
    Set.toFinite _
  have hone : ({m | e.source.matching.partnerOfMan m ≠ e.target.matching.partnerOfMan m} : Set smp.Man).ncard ≤ 1 := by omega
  rw [Set.ncard_le_one_iff hfin] at hone
  set m' := e.source.matching.partnerOfWoman (e.target.matching.partnerOfMan m) with hm'
  have h1 : e.source.matching.partnerOfMan m' = e.target.matching.partnerOfMan m := by
    rw [hm', Matching.partnerOfMan_partnerOfWoman]
  have hm'm : m' ≠ m := by
    intro h; apply hm; rw [← h1, h]
  have h2 : e.source.matching.partnerOfMan m' = e.target.matching.partnerOfMan m' := by
    by_contra h
    exact hm'm (hone h hm)
  exact hm'm (e.target.matching.partnerOfMan_injective _ _ (h2.symm.trans h1))
