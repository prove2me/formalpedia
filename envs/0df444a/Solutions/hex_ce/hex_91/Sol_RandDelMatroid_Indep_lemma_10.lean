-- Prove2me | solution 1 for RandDelMatroid.Indep.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:46:07.449738+00:00
-- url     : https://prove2.me/submissions/63677f12-dccf-433f-9239-43b199a95c00

import Definitions.hex_93.hex_fd.Def_RandDelMatroid_Indep_DecompTree

set_option autoImplicit false

open scoped BigOperators symmDiff
open Set

namespace RandDelMatroid.Indep

variable {β ι : Type}

private theorem emptyCycle (M : Matroid β) : IsCycle M ∅ := by
  refine ⟨∅, by simp, ?_, by simp⟩
  intro A hA
  simp at hA

private theorem circuitCycle {M : Matroid β} {C : Set β} (hC : M.IsCircuit C) :
    IsCycle M C := by
  refine ⟨{C}, by simpa, ?_, by simp⟩
  intro A hA B hB hAB
  simp only [mem_singleton_iff] at hA hB
  exact (hAB (hA.trans hB.symm)).elim

private theorem cycleGround {M : Matroid β} {C : Set β} (hC : IsCycle M C) : C ⊆ M.E := by
  obtain ⟨F, hF, -, rfl⟩ := hC
  exact sUnion_subset fun D hD => (hF D hD).subset_ground

private theorem sumSymmDiff {α V : Type} [DecidableEq α] [AddCommMonoid V]
    (A B : Finset α) (v : α → V) (hv : ∀ x, v x + v x = 0) :
    ∑ x ∈ A ∆ B, v x = (∑ x ∈ A, v x) + ∑ x ∈ B, v x := by
  classical
  let U := A ∪ B
  have hfilter (S : Finset α) (hS : S ⊆ U) : U.filter (· ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => hS h
  have hA : A ⊆ U := Finset.subset_union_left
  have hB : B ⊆ U := Finset.subset_union_right
  have hAB : A ∆ B ⊆ U := Finset.symmDiff_subset_union
  rw [← hfilter (A ∆ B) hAB, Finset.sum_filter, ← hfilter A hA, Finset.sum_filter,
    ← hfilter B hB, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hxU
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;>
    simp [Finset.mem_symmDiff, hxA, hxB, hxU, hv]

private theorem circuitSum {M : Matroid β} {n : ℕ} {v : β → Fin n → ZMod 2}
    (hrep : ∀ S : Set β, S ⊆ M.E → (M.Indep S ↔ LinearIndepOn (ZMod 2) v S))
    {C : Set β} (hC : M.IsCircuit C) (hf : C.Finite) :
    ∑ x ∈ hf.toFinset, v x = 0 := by
  classical
  have hdep : ¬ LinearIndepOn (ZMod 2) v C :=
    fun h => hC.not_indep ((hrep C hC.subset_ground).mpr h)
  simp only [linearIndepOn_iff', not_forall] at hdep
  obtain ⟨t, g, ht, hz, x, hxt, hgx⟩ := hdep
  let s := t.filter (fun y => g y ≠ 0)
  have hs : (↑s : Set β) ⊆ C := fun y hy => ht (Finset.mem_filter.mp hy).1
  have hg (y : β) (hy : y ∈ s) : g y = 1 := by
    have hgy := (Finset.mem_filter.mp hy).2
    exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hgy
  have hsum : ∑ y ∈ s, g y • v y = 0 := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ y ∈ t, g y • v y := Finset.sum_congr rfl fun y _ => by
        by_cases hy : g y = 0 <;> simp [hy]
      _ = 0 := hz
  have heq : (↑s : Set β) = C := by
    apply hC.eq_of_not_indep_subset _ hs
    intro hi
    apply hgx
    exact (linearIndepOn_iff'.mp ((hrep _ (hs.trans hC.subset_ground)).mp hi))
      s g Subset.rfl hsum x (Finset.mem_filter.mpr ⟨hxt, hgx⟩)
  have hsf : s = hf.toFinset := by
    ext y
    exact (show y ∈ (↑s : Set β) ↔ y ∈ C by rw [heq]).trans hf.mem_toFinset.symm
  rw [← hsf, ← hsum]
  exact Finset.sum_congr rfl fun y hy => by rw [hg y hy, one_smul]

private theorem cycleSumIff {M : Matroid β} {n : ℕ} {v : β → Fin n → ZMod 2}
    (hrep : ∀ S : Set β, S ⊆ M.E → (M.Indep S ↔ LinearIndepOn (ZMod 2) v S))
    {C : Set β} (hCE : C ⊆ M.E) (hf : C.Finite) :
    IsCycle M C ↔ ∑ x ∈ hf.toFinset, v x = 0 := by
  classical
  have splitSum {D : Set β} (hDC : D ⊆ C) (hDf : D.Finite) :
      ∑ x ∈ hf.toFinset, v x =
        (∑ x ∈ hDf.toFinset, v x) + ∑ x ∈ (hf.sdiff (t := D)).toFinset, v x := by
    have hU : hDf.toFinset ∪ (hf.sdiff (t := D)).toFinset = hf.toFinset := by
      ext x
      simp only [Finset.mem_union, Finite.mem_toFinset, mem_sdiff]
      constructor
      · rintro (h | h)
        · exact hDC h
        · exact h.1
      · intro h
        by_cases hx : x ∈ D
        · exact Or.inl hx
        · exact Or.inr ⟨h, hx⟩
    have hd : Disjoint hDf.toFinset (hf.sdiff (t := D)).toFinset := by
      rw [Finset.disjoint_left]
      simpa using fun (x : β) (hx : x ∈ D) (hy : x ∈ C ∧ x ∉ D) => hy.2 hx
    rw [← hU, Finset.sum_union hd]
  by_cases hC : C = ∅
  · subst C
    simp [emptyCycle]
  have peel (D : Set β) (hDC : D ⊆ C) (hD : M.IsCircuit D) :
      IsCycle M (C \ D) ↔ ∑ x ∈ hf.toFinset, v x = 0 := by
    rw [splitSum hDC (hf.subset hDC), circuitSum hrep hD (hf.subset hDC), zero_add]
    have hlt : (C \ D).ncard < C.ncard := by
      obtain ⟨x, hx⟩ := hD.nonempty
      apply ncard_lt_ncard (ht := hf)
      refine ssubset_of_subset_of_ne sdiff_subset fun heq => ?_
      have hx' : x ∈ C \ D := by
        rw [heq]
        exact hDC hx
      exact hx'.2 hx
    exact cycleSumIff hrep (sdiff_subset.trans hCE) (hf.sdiff (t := D))
  constructor
  · rintro ⟨F, hF, hd, hEq⟩
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hC
    obtain ⟨D, hDF, -⟩ := mem_sUnion.mp (hEq ▸ hx)
    have hDC : D ⊆ C := hEq ▸ subset_sUnion_of_mem hDF
    apply (peel D hDC (hF D hDF)).mp
    refine ⟨F \ {D}, fun A hA => hF A hA.1, fun _ hA _ hB hAB => hd hA.1 hB.1 hAB, ?_⟩
    ext y
    simp only [mem_sdiff, mem_sUnion, mem_singleton_iff, hEq]
    constructor
    · rintro ⟨⟨A, hAF, hyA⟩, hyD⟩
      exact ⟨A, ⟨hAF, fun h => hyD (h ▸ hyA)⟩, hyA⟩
    · rintro ⟨A, ⟨hAF, hAD⟩, hyA⟩
      exact ⟨⟨A, hAF, hyA⟩, fun hyD => (Set.disjoint_left.mp (hd hAF hDF hAD)) hyA hyD⟩
  · intro hz
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hC
    have hni : ¬ M.Indep C := by
      intro hi
      have hzero := (linearIndepOn_iff'.mp ((hrep C hCE).mp hi)) hf.toFinset
        (fun _ => 1) (by simp) (by simpa using hz) x (hf.mem_toFinset.mpr hx)
      exact one_ne_zero hzero
    obtain ⟨D, hDC, hD⟩ := ((Matroid.not_indep_iff hCE).mp hni).exists_isCircuit_subset
    obtain ⟨F, hF, hd, hEq⟩ := (peel D hDC hD).mpr hz
    have hAF {A : Set β} (hA : A ∈ F) : A ⊆ C \ D := hEq ▸ subset_sUnion_of_mem hA
    refine ⟨insert D F, ?_, ?_, ?_⟩
    · intro A hA
      rcases mem_insert_iff.mp hA with rfl | hA
      · exact hD
      · exact hF A hA
    · intro A hA B hB hAB
      rcases mem_insert_iff.mp hA with hAD | hA <;> rcases mem_insert_iff.mp hB with hBD | hB
      · exact (hAB (hAD.trans hBD.symm)).elim
      · subst A
        exact Set.disjoint_left.mpr fun _ hxD hxB => (hAF hB hxB).2 hxD
      · subst B
        exact Set.disjoint_left.mpr fun _ hxA hxD => (hAF hA hxA).2 hxD
      · exact hd hA hB hAB
    · rw [sUnion_insert, ← hEq, union_sdiff_cancel hDC]
termination_by C.ncard

private theorem binaryCycleSymmDiff {M : Matroid β} (hM : IsBinary M) (hf : M.E.Finite)
    {A B : Set β} (hA : IsCycle M A) (hB : IsCycle M B) : IsCycle M (A ∆ B) := by
  classical
  obtain ⟨n, v, hrep⟩ := hM
  have hAE := cycleGround hA
  have hBE := cycleGround hB
  have hAf := hf.subset hAE
  have hBf := hf.subset hBE
  have hE : A ∆ B ⊆ M.E := (show A ∆ B ⊆ A ∪ B from symmDiff_le_sup).trans (union_subset hAE hBE)
  apply (cycleSumIff hrep hE (hf.subset hE)).mpr
  rw [Set.Finite.toFinset_symmDiff hAf hBf (hf.subset hE), sumSymmDiff _ _ _ (fun x => by
    ext j
    exact (show ∀ z : ZMod 2, z + z = 0 by decide) _),
    (cycleSumIff hrep hAE hAf).mp hA, (cycleSumIff hrep hBE hBf).mp hB, add_zero]

private theorem bigSymmDiff_pointwise (Q : Finset ι) (X Y : ι → Set β) :
    bigSymmDiff Q (fun i => X i ∆ Y i) = bigSymmDiff Q X ∆ bigSymmDiff Q Y := by
  classical
  ext x
  let A := Q.filter (fun i => x ∈ X i)
  let B := Q.filter (fun i => x ∈ Y i)
  let C := Q.filter (fun i => x ∈ X i ∆ Y i)
  have hC : C = A ∆ B := by
    ext i
    dsimp [A, B, C]
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Set.mem_symmDiff]
    tauto
  have hcard (Z : ι → Set β) :
      {i | i ∈ Q ∧ x ∈ Z i}.ncard = (Q.filter (fun i => x ∈ Z i)).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [Set.mem_symmDiff]
  change (Odd {i | i ∈ Q ∧ x ∈ X i ∆ Y i}.ncard) ↔
    (Odd {i | i ∈ Q ∧ x ∈ X i}.ncard ∧ ¬ Odd {i | i ∈ Q ∧ x ∈ Y i}.ncard) ∨
    (Odd {i | i ∈ Q ∧ x ∈ Y i}.ncard ∧ ¬ Odd {i | i ∈ Q ∧ x ∈ X i}.ncard)
  simp only [hcard, ← ZMod.natCast_eq_one_iff_odd]
  change ((C.card : ZMod 2) = 1) ↔ _
  have hz : (C.card : ZMod 2) = (A.card : ZMod 2) + (B.card : ZMod 2) := by
    rw [hC]
    simpa using sumSymmDiff A B (fun _ => (1 : ZMod 2)) (fun _ => by decide)
  rw [hz]
  exact (show ∀ a b : ZMod 2, a + b = 1 ↔ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) by decide) _ _

private theorem subtreeCycleSymmDiff {T : SimpleGraph ι} {Mn : ι → Matroid β} {Q : Finset ι}
    {N : Matroid β} (hN : IsSubtreeMatroid T Mn Q N)
    (hreg : ∀ i, IsRegular (Mn i) ∧ (Mn i).E.Nonempty ∧ (Mn i).E.Finite)
    {A B : Set β} (hA : IsCycle N A) (hB : IsCycle N B) : IsCycle N (A ∆ B) := by
  obtain ⟨X, hX, hXe, rfl⟩ := (hN.2 A).mp hA
  obtain ⟨Y, hY, hYe, rfl⟩ := (hN.2 B).mp hB
  refine (hN.2 _).mpr ⟨fun i => X i ∆ Y i, ?_, ?_, (bigSymmDiff_pointwise Q X Y).symm⟩
  · exact fun i hi => binaryCycleSymmDiff ((hreg i).1 (ZMod 2)) (hreg i).2.2 (hX i hi) (hY i hi)
  · intro i hi j hj hij
    have restrict (A B S : Set β) : (A ∆ B) ∩ S = (A ∩ S) ∆ (B ∩ S) := by
      ext x
      simp only [mem_symmDiff, mem_inter_iff]
      tauto
    rw [restrict, restrict, hXe i hi j hj hij, hYe i hi j hj hij]

private theorem boundaryCycle [Fintype ι] {M : Matroid β} {T : SimpleGraph ι} {Mn : ι → Matroid β}
    (hT : IsUnorderedDecompTree M T Mn) {u v : ι} (huv : T.Adj u v)
    {N : Matroid β} (hN : IsSubtreeMatroid T Mn (attachedComp T u v) N)
    (hS : (edgeBoundary Mn u v).ncard = 3) : IsCycle N (edgeBoundary Mn u v) := by
  classical
  let S := edgeBoundary Mn u v
  let Q := attachedComp T u v
  have hv : v ∈ Q := by
    simp [Q, attachedComp, SimpleGraph.dist_eq_one_iff_adj.mpr huv]
  have hu : u ∉ Q := by simp [Q, attachedComp]
  change S.ncard = 3 at hS
  have hSv : (Mn v).IsCircuit S := by
    rcases hT.2.2.2.1 u v huv with h | h | h
    · have he : S = ∅ := h
      simp [he] at hS
    · have he : S.ncard = 1 := h.1
      omega
    · exact h.2.2.1
  have hdisj {w : ι} (hwu : w ≠ u) (hwv : w ≠ v) : Disjoint S (Mn w).E := by
    apply Set.disjoint_left.mpr
    intro x hx hxw
    by_cases hvw : T.Adj v w
    · exact (Set.disjoint_left.mp (hT.2.2.2.2.2.1 v u w huv.symm hvw hwu.symm))
        ⟨hx.2, hx.1⟩ ⟨hx.2, hxw⟩
    · exact (Set.disjoint_left.mp (hT.2.2.2.2.1 v w hwv.symm hvw)) hx.2 hxw
  let X : ι → Set β := fun i => if i = v then S else ∅
  apply (hN.2 S).mpr
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i _
    by_cases hi : i = v
    · subst i
      simpa [X] using circuitCycle hSv
    · simpa [X, hi] using emptyCycle (Mn i)
  · intro i hi j hj hij
    have hiu : i ≠ u := fun h => hu (h ▸ hi)
    have hju : j ≠ u := fun h => hu (h ▸ hj)
    by_cases hiv : i = v <;> by_cases hjv : j = v
    · subst i j
      rfl
    · subst i
      have hd := hdisj hju hjv
      have he : S ∩ edgeBoundary Mn v j = ∅ := by
        rw [← Set.disjoint_iff_inter_eq_empty]
        exact hd.mono_right Set.inter_subset_right
      simp [X, hjv, he]
    · subst j
      have hd := hdisj hiu hiv
      have he : S ∩ edgeBoundary Mn i v = ∅ := by
        rw [← Set.disjoint_iff_inter_eq_empty]
        exact hd.mono_right Set.inter_subset_left
      simp [X, hiv, he]
    · simp [X, hiv, hjv]
  · ext x
    change x ∈ S ↔ Odd {i | i ∈ Q ∧ x ∈ X i}.ncard
    by_cases hx : x ∈ S
    · have he : {i | i ∈ Q ∧ x ∈ X i} = {v} := by
        ext i
        by_cases hi : i = v
        · subst i
          simp [X, hv, hx]
        · simp [X, hi]
      simp [he, hx]
    · have he : {i | i ∈ Q ∧ x ∈ X i} = ∅ := by
        ext i
        by_cases hi : i = v <;> simp [X, hi, hx]
      simp [he, hx]

end RandDelMatroid.Indep

open RandDelMatroid.Indep in
theorem solution {β ι : Type} [Fintype ι] (M : Matroid β) (T : SimpleGraph ι)
    (Mn : ι → Matroid β) (hT : IsCleanDecompTree M T Mn) (u v : ι) (huv : T.Adj u v)
    (a b c : β) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hS : edgeBoundary Mn u v = {a, b, c}) (Pa Pb Pc : Set β)
    (hPa : IsMinCompletion T Mn (attachedComp T u v) (edgeBoundary Mn u v) a Pa)
    (hPb : IsMinCompletion T Mn (attachedComp T u v) (edgeBoundary Mn u v) b Pb)
    (hPc : IsMinCompletion T Mn (attachedComp T u v) (edgeBoundary Mn u v) c Pc) :
    Pc.ncard ≤ Pa.ncard + Pb.ncard := by
  classical
  let S := edgeBoundary Mn u v
  let Q := attachedComp T u v
  let N := subtreeMatroid T Mn Q
  have hN : IsSubtreeMatroid T Mn Q N := by
    by_cases h : ∃ N', IsSubtreeMatroid T Mn Q N'
    · simpa [N, subtreeMatroid, h] using h.choose_spec
    · have hground := hPa.1.2.subset_ground (show a ∈ insert a Pa by simp)
      change a ∈ N.E at hground
      simp [N, subtreeMatroid, h] at hground
  have hcard : S.ncard = 3 := by
    change (edgeBoundary Mn u v).ncard = 3
    rw [hS, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hbc]
    · simp [hab, hac]
  have hScyc := boundaryCycle hT.1 huv hN hcard
  have hreg := hT.1.2.2.1
  have hcycle := subtreeCycleSymmDiff hN hreg
    (subtreeCycleSymmDiff hN hreg (circuitCycle hPa.1.2) (circuitCycle hPb.1.2)) hScyc
  have hcancel : ((insert a Pa ∆ insert b Pb) ∆ S) = insert c (Pa ∆ Pb) := by
    ext x
    change x ∈ ((insert a Pa ∆ insert b Pb) ∆ edgeBoundary Mn u v) ↔ _
    have ha : x ∈ Pa → x ∉ edgeBoundary Mn u v := fun hx => (hPa.1.1 hx).2
    have hb : x ∈ Pb → x ∉ edgeBoundary Mn u v := fun hx => (hPb.1.1 hx).2
    simp only [Set.mem_symmDiff, mem_insert_iff, mem_singleton_iff, hS] at ha hb ⊢
    by_cases hxa : x = a
    · have hxb : x ≠ b := hxa ▸ hab
      have hxc : x ≠ c := hxa ▸ hac
      simp_all
    · by_cases hxb : x = b
      · have hxc : x ≠ c := hxb ▸ hbc
        simp_all
      · by_cases hxc : x = c <;> simp_all
  change IsCycle N ((insert a Pa ∆ insert b Pb) ∆ S) at hcycle
  rw [hcancel] at hcycle
  obtain ⟨F, hF, -, hEq⟩ := hcycle
  have hc : c ∈ ⋃₀ F := hEq ▸ (mem_insert c (Pa ∆ Pb))
  obtain ⟨D, hDF, hcD⟩ := mem_sUnion.mp hc
  let P := D \ {c}
  have hDX : D ⊆ insert c (Pa ∆ Pb) := hEq ▸ subset_sUnion_of_mem hDF
  have hP : P ⊆ Pa ∆ Pb := by
    intro x hx
    rcases mem_insert_iff.mp (hDX hx.1) with h | h
    · exact (hx.2 (mem_singleton_iff.mpr h)).elim
    · exact h
  have hPs : P ⊆ Pa ∪ Pb := hP.trans symmDiff_le_sup
  have hPcand : IsCompletion T Mn Q S c P := by
    refine ⟨hPs.trans (union_subset hPa.1.1 hPb.1.1), ?_⟩
    change N.IsCircuit (insert c (D \ {c}))
    rw [insert_sdiff_singleton, insert_eq_of_mem hcD]
    exact hF D hDF
  have hgroundfinite : (groundOf Mn Q).Finite := by
    refine (finite_iUnion fun i : ι => (hreg i).2.2).subset ?_
    intro x hx
    by_contra hn
    simp only [mem_iUnion, not_exists] at hn
    have he : {i | i ∈ Q ∧ x ∈ (Mn i).E} = ∅ := by
      ext i
      simp [hn i]
    change Odd {i | i ∈ Q ∧ x ∈ (Mn i).E}.ncard at hx
    simp [he] at hx
  have hfinite : (Pa ∪ Pb).Finite :=
    hgroundfinite.subset (union_subset (hPa.1.1.trans sdiff_subset) (hPb.1.1.trans sdiff_subset))
  exact (hPc.2 P hPcand).trans ((ncard_le_ncard hPs hfinite).trans (ncard_union_le Pa Pb))
