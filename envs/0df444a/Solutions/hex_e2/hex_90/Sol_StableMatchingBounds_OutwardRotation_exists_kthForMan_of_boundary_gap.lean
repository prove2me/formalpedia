-- Prove2me | solution 1 for StableMatchingBounds.OutwardRotation.exists_kthForMan_of_boundary_gap
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:53:21.991177+00:00
-- url     : https://prove2.me/submissions/6d8b18e8-4bcc-46dd-9cc2-100fee0fbf74

import Mathlib
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.UpperLower.Principal
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_a7.hex_03.Def_StableMatchingBounds_Cone_PartnerChanges
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n}
    (D E : LowerSet (Rotation smp)) (dir : OutwardDirection) (m : smp.Man)
    {k : ℕ} (hk : 0 < k) (hGap : k ≤ dir.boundaryGap D E m) :
    ∃ ρ : OutwardRotation.ManChain D dir m,
      OutwardRotation.kthForMan D dir m k = some ρ ∧
        (match dir with
        | .forward => ρ.val.toRotation ∈ E
        | .backward => ρ.val.toRotation ∉ E) := by
  classical
  cases k with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k =>
    have existsKth (d : OutwardDirection) (A : Set (OutwardRotation.ManChain D d m))
        (hLower : ∀ {ρ σ}, ρ ≤ σ → σ ∈ A → ρ ∈ A)
        (hCount : k + 1 ≤ A.ncard) :
        ∃ ρ ∈ A, OutwardRotation.kthForMan D d m (k + 1) = some ρ := by
      let chain := OutwardRotation.manChainList D d m
      have hMem (ρ : OutwardRotation.ManChain D d m) : ρ ∈ chain := by
        letI : Fintype (OutwardRotation.ManChain D d m) := Fintype.ofFinite _
        simp [chain, OutwardRotation.manChainList]
      let position (ρ : OutwardRotation.ManChain D d m) : Fin chain.length :=
        Classical.choose (List.mem_iff_get.mp (hMem ρ))
      have hGet (ρ : OutwardRotation.ManChain D d m) : chain.get (position ρ) = ρ :=
        Classical.choose_spec (List.mem_iff_get.mp (hMem ρ))
      let index (ρ : OutwardRotation.ManChain D d m) : ℕ := (position ρ).val
      have hIndexInj : Function.Injective index := by
        intro ρ σ h
        have hPos : position ρ = position σ := Fin.ext h
        rw [← hGet ρ, ← hGet σ, hPos]
      have hNotAllBefore (hBefore : ∀ ρ ∈ A, index ρ < k) : False := by
        have hCard := Set.ncard_le_ncard_of_injOn (t := (Finset.range k : Set ℕ)) index
          (fun ρ hρ => Finset.mem_range.mpr (hBefore ρ hρ)) hIndexInj.injOn
          (Finset.range k).finite_toSet
        rw [Set.ncard_coe_finset, Finset.card_range] at hCard
        exact (Nat.not_succ_le_self k) (hCount.trans hCard)
      have hkLt : k < chain.length := by
        by_contra! h
        exact hNotAllBefore (fun ρ _ => (position ρ).isLt.trans_le h)
      let ρ := chain[k]'hkLt
      have hρ : ρ ∈ A := by
        by_contra hNotMem
        apply hNotAllBefore
        intro σ hσ
        by_contra! hle
        have hSorted : chain.SortedLE :=
          (OutwardRotation.manChainList_sorted_lt D d m).sortedLT.sortedLE
        have hOrder := hSorted.monotone_get
          (a := ⟨k, hkLt⟩) (b := position σ) hle
        rw [hGet σ, List.get_eq_getElem] at hOrder
        exact hNotMem (hLower hOrder hσ)
      exact ⟨ρ, hρ, List.getElem?_eq_some_iff.mpr ⟨hkLt, rfl⟩⟩
    let cut (A : LowerSet (Rotation smp)) := (A : Set (Rotation smp)) ∩ Rotation.manChain m
    have countOfGap (d : OutwardDirection) (A : Set (OutwardRotation.ManChain D d m))
        (B C : LowerSet (Rotation smp)) (h : k + 1 ≤ boundary B m - boundary C m)
        (lift : (cut B \ cut C : Set (Rotation smp)) → A)
        (hLift : ∀ τ, (lift τ).val.val.toRotation = τ.val) :
        k + 1 ≤ A.ncard := by
      have hDiff := Set.le_ncard_diff (cut C) (cut B)
      have hInj : Function.Injective lift := by
        intro ρ σ hEq
        apply Subtype.ext
        rw [← hLift ρ, ← hLift σ, hEq]
      have hCard := Nat.card_le_card_of_injective lift hInj
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hCard
      exact h.trans (hDiff.trans hCard)
    cases dir with
    | forward =>
      let A : Set (OutwardRotation.ManChain D .forward m) := {ρ | ρ.val.toRotation ∈ E}
      have hLower {ρ σ : OutwardRotation.ManChain D .forward m} (h : ρ ≤ σ)
          (hσ : σ ∈ A) : ρ ∈ A :=
        E.lower ((OutwardRotation.forward_le_iff ρ.val σ.val).mp h) hσ
      let lift (τ : (cut E \ cut D : Set (Rotation smp))) : A := by
        have hm : τ.val.ContainsMan m := τ.property.1.2
        have hD : τ.val ∉ D := fun h => τ.property.2 ⟨h, hm⟩
        exact ⟨⟨(⟨τ.val, hD⟩ : ForwardRotation D), hm⟩, τ.property.1.1⟩
      obtain ⟨ρ, hρE, hρ⟩ := existsKth .forward A hLower
        (countOfGap .forward A E D hGap lift (fun _ => rfl))
      exact ⟨ρ, hρ, hρE⟩
    | backward =>
      let A : Set (OutwardRotation.ManChain D .backward m) := {ρ | ρ.val.toRotation ∉ E}
      have hLower {ρ σ : OutwardRotation.ManChain D .backward m} (h : ρ ≤ σ)
          (hσ : σ ∈ A) : ρ ∈ A :=
        fun hρ => hσ (E.lower ((OutwardRotation.backward_le_iff ρ.val σ.val).mp h) hρ)
      let lift (τ : (cut D \ cut E : Set (Rotation smp))) : A := by
        have hm : τ.val.ContainsMan m := τ.property.1.2
        have hE : τ.val ∉ E := fun h => τ.property.2 ⟨h, hm⟩
        exact ⟨⟨OrderDual.toDual (⟨τ.val, τ.property.1.1⟩ : {ρ : Rotation smp // ρ ∈ D}),
          hm⟩, hE⟩
      obtain ⟨ρ, hρE, hρ⟩ := existsKth .backward A hLower
        (countOfGap .backward A D E hGap lift (fun _ => rfl))
      exact ⟨ρ, hρ, hρE⟩
