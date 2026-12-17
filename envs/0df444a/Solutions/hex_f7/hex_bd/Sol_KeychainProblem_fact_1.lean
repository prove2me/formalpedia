-- Prove2me | solution 1 for KeychainProblem.fact_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:09:54.315249+00:00
-- url     : https://prove2.me/submissions/c11be150-95f3-4e0d-8999-8ff005688bfe

import Definitions.hex_3b.hex_d0.Def_KeychainProblem_Auctions

open KeychainProblem

theorem solution (m : ℕ) (f : Finset (Fin m) → ℝ) (hf : IsAntichainFn f) :
    CompDesignBFM.IsXOS f ∧ IsMonotoneSF f ∧ IsNormalized f := by
  classical
  obtain ⟨c,T,w,hw,_,hf⟩ := hf
  let wt := fun (A : Finset (Fin m)) => ∑ i ∈ A, w i
  let ac := fun S => Finset.univ.filter (IsAntichainIn T S)
  have greatest (S : Finset (Fin m)) :
      IsGreatest (wt '' (↑(ac S) : Set (Finset (Fin m)))) (f S) := by
    have hem : (∅ : Finset (Fin m)) ∈ ac S := by simp [ac, IsAntichainIn]
    obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image (ac S) wt ⟨_,hem⟩
    have heq : f S = wt A := by
      rw [hf, kAntichainValue]
      apply IsGreatest.csSup_eq
      constructor
      · refine ⟨fun _ => A, fun _ => (Finset.mem_filter.mp hA).2, ?_⟩
        simp [wt]
      · rintro r ⟨F,hF,rfl⟩
        have hU : Finset.univ.biUnion F = F 0 := by
          ext i
          simp
        rw [hU]
        exact hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF 0⟩)
    rw [heq]
    exact ⟨⟨A,hA,rfl⟩, fun _ ⟨B,hB,e⟩ => e ▸ hmax B hB⟩
  let clause := fun (A : Finset (Fin m)) (i : Fin m) => if i ∈ A then w i else 0
  have eval (A S : Finset (Fin m)) : ∑ i ∈ S, clause A i = wt (S ∩ A) := by
    rw [show S ∩ A = S.filter (fun i => i ∈ A) by ext; simp]
    simp [wt, clause, Finset.sum_filter]
  refine ⟨⟨(ac Finset.univ).image clause, fun S => ?_⟩, ?_, ?_⟩
  · obtain ⟨⟨A,hA,hval⟩,hub⟩ := greatest S
    have h := (Finset.mem_filter.mp hA).2
    constructor
    · refine ⟨clause A, Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨by simp, Finset.subset_univ _, h.2⟩, rfl⟩, ?_⟩
      change ∑ i ∈ S, clause A i = f S
      rw [eval, Finset.inter_eq_right.mpr h.1, hval]
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hv
      change ∑ i ∈ S, clause B i ≤ f S
      rw [eval]
      exact hub ⟨_, Finset.mem_filter.mpr ⟨by simp, Finset.inter_subset_left,
        fun i hi j hj => (Finset.mem_filter.mp hB).2.2 i (Finset.mem_inter.mp hi).2 j (Finset.mem_inter.mp hj).2⟩,rfl⟩
  · intro S U hSU
    obtain ⟨A,hA,hval⟩ := (greatest S).1
    have h := (Finset.mem_filter.mp hA).2
    exact (greatest U).2 ⟨A, Finset.mem_filter.mpr ⟨by simp, h.1.trans hSU, h.2⟩,hval⟩
  · obtain ⟨A,hA,hval⟩ := (greatest ∅).1
    have h := (Finset.mem_filter.mp hA).2.1
    simpa [IsNormalized, wt, Finset.subset_empty.mp h] using hval.symm
