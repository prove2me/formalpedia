-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.color_rank_drop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:31:12.740641+00:00
-- url     : https://prove2.me/submissions/3b71368c-bb13-4b30-87fd-aa065c52ea5e

import Theorems.hex_12.hex_b5.Thm_GroupLabeledMatroid_Proximity_closure_equivalence
open scoped Pointwise

open GroupLabeledMatroid.Proximity

namespace P2M_L16R

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

lemma b_mem {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E} (h : IsCostOrder c B b)
    (j : Fin r) : b j ∈ B := by
  rw [← h.2.1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma basePrefix_subset {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (h : IsCostOrder c B b) (k : ℕ) : basePrefix b k ⊆ B := by
  intro x hx
  unfold basePrefix at hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact b_mem h j

lemma basePrefix_succ {r : ℕ} (b : Fin r → E) (i : Fin r) :
    basePrefix b (i.val + 1) = insert (b i) (basePrefix b i.val) := by
  ext x
  simp only [basePrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
    · exact Or.inr ⟨j, h1, rfl⟩
    · exact Or.inl (by rw [Fin.ext h1])
  · rintro (h1 | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self _, h1.symm⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

lemma eRk_ne_top (N : Matroid E) (X : Set E) : N.eRk X ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.encard_ne_top_iff.2 (Set.toFinite X)) (N.eRk_le_encard X)

lemma eRk_contract_single {N : Matroid E} {b : E} (hb : N.Indep {b}) (Y : Set E)
    (hY : Y ⊆ (N.contract {b}).E) :
    (N.contract {b}).eRk Y + 1 = N.eRk (insert b Y) := by
  obtain ⟨J, hJ⟩ := (N.contract {b}).exists_isBasis Y hY
  have h2 := hb.union_isBasis_union_of_contract_isBasis hJ
  have hbJ : b ∉ J := fun hh => by
    have := hY (hJ.subset hh)
    rw [Matroid.contract_ground] at this
    exact this.2 rfl
  rw [hJ.eRk_eq_encard, ← Set.union_singleton, h2.eRk_eq_encard, Set.union_singleton,
    Set.encard_insert_of_notMem hbJ]

open Classical in
lemma eRk_insert_ite (N : Matroid E) (b : E) (hbE : b ∈ N.E) (X : Set E) :
    N.eRk (insert b X) = N.eRk X + (if b ∈ N.closure X then 0 else 1) := by
  split_ifs with h
  · rw [add_zero, ← N.eRk_closure_eq (insert b X), N.closure_insert_eq_of_mem_closure h,
      N.eRk_closure_eq]
  · exact Matroid.eRk_insert_eq_add_one ⟨hbE, h⟩

end P2M_L16R

open P2M_L16R in
theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (A B : Finset E)
    (hblock : IsBlockPair M ℓ c A B) {r : ℕ} (hr : 0 < r)
    (b : Fin r → E) (horder : IsCostOrder c B b) (i : Fin r) (h : G) :
    rankOn (stageMinor M b i.val) (stageColor M ℓ b i.val h) =
      rankOn (stageMinor M b (i.val + 1)) (stageColor M ℓ b (i.val + 1) h) +
        (if h ∈ stageH M ℓ c b i then 1 else 0) := by
  classical
  have hBbase := hblock.2.1.1
  set N := stageMinor M b i.val with hNdef
  set P := basePrefix b i.val with hPdef
  have hPind : M.Indep (P : Set E) :=
    hBbase.indep.subset (by exact_mod_cast basePrefix_subset horder i.val)
  have hbB : b i ∈ B := b_mem horder i
  have hbP : b i ∉ P := by
    rw [hPdef]; unfold basePrefix
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro j hj hji
    rw [horder.1 hji] at hj; exact lt_irrefl _ hj
  have hN1 : stageMinor M b (i.val + 1) = N.contract {b i} := by
    rw [hNdef]; unfold stageMinor
    rw [Matroid.contract_contract, basePrefix_succ, Finset.coe_insert, Set.insert_eq,
      Set.union_comm]
  have hbind : N.Indep {b i} := by
    rw [hNdef]; unfold stageMinor
    rw [hPind.contract_indep_iff]
    refine ⟨by simpa using hbP, hBbase.indep.subset ?_⟩
    intro x hx
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hbB
    · exact basePrefix_subset horder i.val hx
  have hbE : b i ∈ N.E := hbind.subset_ground (Set.mem_singleton _)
  set X := stageColor M ℓ b i.val h with hXdef
  have hX1 : ((stageColor M ℓ b (i.val + 1) h : Finset E) : Set E) = (X : Set E) \ {b i} := by
    rw [hXdef]; unfold stageColor
    rw [basePrefix_succ, Finset.sdiff_insert, Finset.coe_erase]
  have hXE : (X : Set E) ⊆ N.E := by
    intro x hx
    rw [hXdef] at hx; unfold stageColor colorClass ground at hx
    simp only [Finset.coe_sdiff, Finset.coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_toFinset] at hx
    rw [hNdef]; unfold stageMinor; rw [Matroid.contract_ground]
    exact ⟨hx.1.1, hx.2⟩
  have hYE : (X : Set E) \ {b i} ⊆ (N.contract {b i}).E := by
    rw [Matroid.contract_ground]; exact Set.diff_subset_diff_left hXE
  have h1 := eRk_contract_single hbind _ hYE
  rw [Set.insert_diff_singleton, eRk_insert_ite N (b i) hbE] at h1
  -- membership in stageH
  have hH : h ∈ stageH M ℓ c b i ↔ b i ∈ N.closure (X : Set E) := by
    rw [closure_equivalence M ℓ c A B hblock hr b horder i h]
    unfold stageH
    rw [Finset.mem_filter]
    constructor
    · exact fun hh => hh.2
    · intro hh
      refine ⟨?_, hh⟩
      have hcl : b i ∈ N.closure (X : Set E) :=
        (closure_equivalence M ℓ c A B hblock hr b horder i h).2 hh
      by_contra hni
      have hXe : X = ∅ := by
        rw [hXdef]; unfold stageColor colorClass
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_filter] at hx
        exact hni (Finset.mem_image.2 ⟨x, hx.1.1, hx.1.2⟩)
      rw [hXe, Finset.coe_empty] at hcl
      rw [(Matroid.empty_indep N).mem_closure_iff_of_notMem (Set.notMem_empty _),
        insert_empty_eq] at hcl
      exact hcl.not_indep hbind
  unfold rankOn
  rw [hN1, hX1]
  have hfa := eRk_ne_top (N.contract {b i}) ((X : Set E) \ {b i})
  have hfb := eRk_ne_top N (X : Set E)
  by_cases hh : h ∈ stageH M ℓ c b i
  · have hcl := hH.1 hh
    rw [if_pos hh]
    rw [if_pos hcl, add_zero] at h1
    rw [← h1, ENat.toNat_add hfa (by simp)]; rfl
  · have hcl : b i ∉ N.closure (X : Set E) := fun hc => hh (hH.2 hc)
    rw [if_neg hh, add_zero]
    rw [if_neg hcl] at h1
    have := congrArg ENat.toNat h1
    rw [ENat.toNat_add hfa (by simp), ENat.toNat_add hfb (by simp)] at this
    omega
