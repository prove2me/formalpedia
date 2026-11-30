-- Prove2me | solution 1 for RelatedSchedFPTAS796.Main.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T14:13:54.182598+00:00
-- url     : https://prove2.me/submissions/37bfade0-ff9d-4273-a3ee-b17ebefdf02b

import Definitions.hex_0a.hex_b5.Def_RelatedSchedFPTAS796_Main_RandomPartition

set_option autoImplicit false

open RelatedSchedFPTAS796.Main

private theorem collisionCard {N K : ℕ} (x y : Fin N) (hxy : x ≠ y) :
    (Finset.univ.filter (fun f : Fin N → Fin K => f x = f y)).card * K = K ^ N := by
  classical
  let E := {f : Fin N → Fin K // f x = f y}
  let e : (Fin N → Fin K) ≃ E × Fin K :=
    { toFun := fun f => (⟨Function.update f x (f y), by simp [Function.update, hxy.symm]⟩, f x)
      invFun := fun p => Function.update p.1.val x p.2
      left_inv := by
        intro f
        ext i
        by_cases hi : i = x <;> simp [Function.update, hi]
      right_inv := by
        rintro ⟨⟨f, hf⟩, a⟩
        apply Prod.ext
        · apply Subtype.ext
          ext i
          by_cases hi : i = x
          · subst i
            simpa [Function.update, hxy.symm] using congrArg Fin.val hf.symm
          · simp [Function.update, hi]
        · simp }
  simpa [E, Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun] using (Fintype.card_congr e).symm

theorem solution (N k : ℕ) (hk : 0 < k) (Y : Finset (Fin N)) (hY : Y.card ≤ k) :
    (1 / 4 : ℝ) ≤ partitionProb N (k ^ 2) (fun f => ∀ i, partCount f Y i ≤ 1) := by
  classical
  let K := k ^ 2
  let pairs := (Y ×ˢ Y).filter (fun p => p.1 < p.2)
  let flipPairs := pairs.image Prod.swap
  have hdis : Disjoint pairs flipPairs := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    exact (lt_asymm (Finset.mem_filter.mp hq).2) (Finset.mem_filter.mp hp).2
  have hpair : 2 * pairs.card ≤ Y.card ^ 2 := by
    have hsub : pairs ∪ flipPairs ⊆ Y ×ˢ Y := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact (Finset.mem_filter.mp hp).1
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have h := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        exact Finset.mem_product.mpr ⟨h.2, h.1⟩
    have hh := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Finset.card_product] at hh
    simpa [flipPairs, Finset.card_image_of_injective _ Prod.swap_injective, two_mul, pow_two] using hh
  have hpairK : 2 * pairs.card ≤ K := hpair.trans (Nat.pow_le_pow_left hY 2)
  let good (f : Fin N → Fin K) := ∀ i, partCount f Y i ≤ 1
  let bad := Finset.univ.filter (fun f => ¬ good f)
  let coll (p : Fin N × Fin N) := Finset.univ.filter (fun f : Fin N → Fin K => f p.1 = f p.2)
  have hbadsub : bad ⊆ pairs.biUnion coll := by
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    change ¬ (∀ i, partCount f Y i ≤ 1) at hf'
    push Not at hf'
    obtain ⟨i, hi⟩ := hf'
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < (Y.filter (fun x => f x = i)).card from hi)
    obtain ⟨hxY, hxC⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyY, hyC⟩ := Finset.mem_filter.mp hy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxY, hyY⟩, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC.trans hyC.symm⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyY, hxY⟩, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyC.trans hxC.symm⟩⟩
  have hbad : bad.card * K ≤ pairs.card * K ^ N := by
    calc
      _ ≤ (∑ p ∈ pairs, (coll p).card) * K :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card hbadsub).trans Finset.card_biUnion_le)
      _ = ∑ p ∈ pairs, (coll p).card * K := Finset.sum_mul ..
      _ = _ := by
        rw [Finset.sum_congr rfl (fun p hp => collisionCard p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2))]
        rw [Finset.sum_const, nsmul_eq_mul]
        rfl
  have hK : 0 < K := pow_pos hk _
  have hb2 : 2 * bad.card ≤ K ^ N := by
    apply Nat.le_of_mul_le_mul_right (c := K)
    · calc
        (2 * bad.card) * K = 2 * (bad.card * K) := by ac_rfl
        _ ≤ 2 * (pairs.card * K ^ N) := Nat.mul_le_mul_left _ hbad
        _ = (2 * pairs.card) * K ^ N := by ac_rfl
        _ ≤ K * K ^ N := Nat.mul_le_mul_right _ hpairK
        _ = _ := Nat.mul_comm ..
    · exact hK
  have htotal : (Finset.univ.filter good).card + bad.card = K ^ N := by
    simpa [bad, Fintype.card_fun] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin N → Fin K))) good)
  have htotalR : ((Finset.univ.filter good).card : ℝ) + bad.card = (K : ℝ) ^ N := by exact_mod_cast htotal
  have hb2R : 2 * (bad.card : ℝ) ≤ (K : ℝ) ^ N := by exact_mod_cast hb2
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hprob : (1 / 4 : ℝ) ≤ ((Finset.univ.filter good).card : ℝ) / (K : ℝ) ^ N := by
    apply (le_div_iff₀ (pow_pos hKR N)).2
    linarith [pow_pos hKR N]
  have hf := Finset.filter_congr_decidable Finset.univ good (Classical.decPred good)
  unfold partitionProb
  have h := congrArg (fun s : Finset (Fin N → Fin K) => (s.card : ℝ) / (K : ℝ) ^ N) hf
  exact le_trans hprob (le_of_eq h.symm)
