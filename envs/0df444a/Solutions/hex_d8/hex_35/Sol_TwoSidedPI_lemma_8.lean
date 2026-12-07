-- Prove2me | solution 1 for TwoSidedPI.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T20:21:28.528066+00:00
-- url     : https://prove2.me/submissions/e79f3c5f-93bf-44bf-ae14-b4588a346fdd

import Mathlib
import Definitions.hex_66.hex_71.Def_TwoSidedPI_OptB
import Theorems.hex_aa.hex_0c.Thm_TwoSidedPI_lemma_6_ineq_2

open TwoSidedPI

theorem solution {B : Type*} [Fintype B] [DecidableEq B] (M : Matroid B) (hE : M.E = Set.univ)
    (v : B → ℝ) (hv : ∀ k, 0 ≤ v k) (r : ℕ) (AB V : Finset B) (hdisj : Disjoint AB V)
    (hind : M.Indep ↑(AB ∪ V)) (hcard : (AB ∪ V).card ≤ r) :
    ∑ i ∈ V, thrPt M v AB r i ≤ (optB M v AB r : WithTop ℝ) := by
  have hcan : ∀ i ∈ V, CanAdd M AB r i := by
    intro i hi
    have hsub : insert i AB ⊆ AB ∪ V :=
      Finset.insert_subset (Finset.mem_union_right AB hi) Finset.subset_union_left
    exact ⟨hind.subset (Finset.coe_subset.mpr hsub), le_trans (Finset.card_le_card hsub) hcard⟩
  have hcoe_sum : ∀ (S : Finset B) (f : B → ℝ),
      ∑ i ∈ S, ((f i : ℝ) : WithTop ℝ) = ((∑ i ∈ S, f i : ℝ) : WithTop ℝ) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, ih, WithTop.coe_add]
  have hsum_eq : ∑ i ∈ V, thrPt M v AB r i =
      ((∑ i ∈ V, (optB M v AB r - optB M v (insert i AB) r) : ℝ) : WithTop ℝ) := by
    rw [← hcoe_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold thrPt
    classical
    rw [if_pos (hcan i hi)]
  rw [hsum_eq, WithTop.coe_le_coe]
  have htele : ∀ S : Finset B, S ⊆ V →
      ∑ i ∈ S, (optB M v AB r - optB M v (insert i AB) r) ≤ optB M v AB r - optB M v (AB ∪ S) r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert i S hiS ih =>
      intro hsub
      have hSsub : S ⊆ V := (Finset.subset_insert i S).trans hsub
      have hiV : i ∈ V := hsub (Finset.mem_insert_self i S)
      have hiAB : i ∉ AB := fun h => Finset.disjoint_left.mp hdisj h hiV
      have hiABS : i ∉ AB ∪ S := by
        rw [Finset.mem_union]; push Not; exact ⟨hiAB, hiS⟩
      have hsub_u : insert i (AB ∪ S) ⊆ AB ∪ V := by
        rw [← Finset.union_insert]
        exact Finset.union_subset_union_right hsub
      have hind_i : M.Indep ↑(insert i (AB ∪ S)) := hind.subset (Finset.coe_subset.mpr hsub_u)
      have hcard_i : (insert i (AB ∪ S)).card ≤ r := le_trans (Finset.card_le_card hsub_u) hcard
      have hstep := lemma_6_ineq_2 M hE v hv i AB (AB ∪ S) r Finset.subset_union_left hiABS hind_i hcard_i
      have hih := ih hSsub
      rw [Finset.sum_insert hiS, Finset.union_insert]
      linarith
  have hmain := htele V (Finset.Subset.refl V)
  have hnonneg : 0 ≤ optB M v (AB ∪ V) r := by
    unfold optB
    classical
    set F := Finset.univ.filter
      (fun B' : Finset B => Disjoint B' (AB ∪ V) ∧ M.Indep ↑(B' ∪ (AB ∪ V)) ∧ (B' ∪ (AB ∪ V)).card ≤ r)
    have hmem0 : (∅ : Finset B) ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_left _, ?_, ?_⟩
      · simpa using hind
      · simpa using hcard
    have hF : F.Nonempty := ⟨∅, hmem0⟩
    rw [dif_pos hF]
    have hle : (∑ k ∈ (∅ : Finset B), v k) ≤ F.sup' hF (fun B' => ∑ k ∈ B', v k) :=
      Finset.le_sup' (fun B' => ∑ k ∈ B', v k) hmem0
    simpa only [Finset.sum_empty] using hle
  linarith
