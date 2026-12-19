-- Prove2me | solution 1 for LipStableCA.lower_bound_every_n
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:52.230152+00:00
-- url     : https://prove2.me/submissions/d9446f68-6413-4950-aa90-496587023c5e

import Definitions.hex_e0.hex_c9.Def_LipStableCA_hardProfile
import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz

open LipStableCA

open ComplementFreeCA.CFRounding
open Classical

private theorem gap_eq : entropyGap * Real.log 2 = (3 / 4) * Real.log 3 - Real.log 2 := by
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have he : Real.log 4 = 2 * Real.log 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 2
  unfold entropyGap Real.logb
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0), Real.log_one, he]
  field_simp
  ring

private theorem gap_lower : 1 / 8 ≤ entropyGap := by
  have hh := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hp : Real.log ((2 : ℝ)^3) ≤ Real.log ((3 : ℝ)^2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hp
  norm_num at hp
  apply le_of_mul_le_mul_right _ hh
  rw [gap_eq]
  linarith

private theorem length_bound {m : ℕ} (hm : 32 ≤ m) :
    2 ≤ (codeLength m : ℝ) ∧ entropyGap * pairCount m ≤ 2 * (codeLength m : ℝ) := by
  have h : (16 : ℝ) ≤ pairCount m := by
    exact_mod_cast (show 16 ≤ pairCount m by unfold pairCount; omega)
  have hg : 2 ≤ entropyGap * (pairCount m : ℝ) := by nlinarith [gap_lower]
  have ha : 2 ≤ codeLength m := by
    unfold codeLength
    apply Nat.le_floor
    simpa using hg
  have hb' : (2 : ℝ) ≤ codeLength m := by exact_mod_cast ha
  have hc : entropyGap * (pairCount m : ℝ) < (codeLength m : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨hb', by linarith⟩

private theorem length_pos {m : ℕ} (hm : 32 ≤ m) : 0 < (codeLength m : ℝ) := by
  linarith [(length_bound hm).1]

private def bitItem {m : ℕ} (s : Fin (pairCount m) → Bool) (l : Fin (pairCount m)) : Fin m :=
  ⟨2 * l.val + (if s l then 1 else 0), by
    have := l.isLt
    unfold pairCount at this
    split <;> omega⟩

private theorem bitItem_eq {m : ℕ} {s t : Fin (pairCount m) → Bool} {l j : Fin (pairCount m)}
    (h : bitItem s l = bitItem t j) : l = j ∧ s l = t j := by
  have h' := congrArg Fin.val h
  simp only [bitItem] at h'
  cases hs : s l <;> cases ht : t j <;> simp [hs, ht] at h' <;> first | omega | exact ⟨Fin.ext (by omega), rfl⟩

private theorem bundle_image {m : ℕ} (z : CodeMap m) (b : Code m) :
    codeBundle z b = Finset.univ.image (bitItem (z b)) := by
  ext j
  simp only [codeBundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    ← Fin.val_inj, bitItem]
  exact exists_congr fun l => eq_comm

private theorem bundle_card {m : ℕ} (z : CodeMap m) (b : Code m) :
    (codeBundle z b).card = pairCount m := by
  rw [bundle_image, Finset.card_image_of_injective _ (fun _ _ h => (bitItem_eq h).1)]
  simp

private theorem item_in {m : ℕ} (z : CodeMap m) (b : Code m) (l : Fin (pairCount m)) :
    bitItem (z b) l ∈ codeBundle z b := by
  rw [bundle_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem item_out {m : ℕ} (z : CodeMap m) (b c : Code m) (l : Fin (pairCount m))
    (hl : z b l ≠ z c l) : bitItem (z b) l ∉ codeBundle z c := by
  rw [bundle_image]
  intro hin
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hin
  obtain ⟨rfl, he⟩ := bitItem_eq hj
  exact hl he.symm

private theorem bundle_inj {m : ℕ} {z : CodeMap m} (hz : IsCodeMap z) :
    Function.Injective (codeBundle z) := by
  intro b c he
  by_contra hn
  have hh : z b = z c := by
    funext l
    by_contra hl
    apply item_out z b c l hl
    rw [← he]
    exact item_in z b l
  have := hz b c hn
  rw [hh, hammingDist_self, Nat.cast_zero] at this
  exact (not_lt_of_ge (by positivity)) this

private theorem ham_le {m : ℕ} (b σ : Code m) : (hammingDist b σ : ℝ) ≤ (codeLength m : ℝ) := by
  exact_mod_cast (show hammingDist b σ ≤ codeLength m by
    simpa using (hammingDist_le_card_fintype (x := b) (y := σ)))

private theorem bonus_nn {m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (σ b : Code m) : 0 ≤ bonus ϵ σ b :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (ham_le b σ))

private theorem bonus_exact {m : ℕ} (hm : 32 ≤ m) (ϵ : ℝ) (σ b : Code m) :
    bonus ϵ σ b = 16 * ϵ - 16 * ϵ / (codeLength m : ℝ) * (hammingDist b σ : ℝ) := by
  rw [bonus, mul_sub, div_mul_cancel₀ _ (length_pos hm).ne']

private theorem bonus_le {m : ℕ} (hm : 32 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (σ b : Code m) :
    bonus ϵ σ b ≤ 16 * ϵ := by
  rw [bonus_exact hm]
  exact sub_le_self _ (by positivity)

private theorem observation_4_17 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16) (σ : Code m) :
    (∀ b, welfare (hardProfile z ϵ σ) (goodAlloc z b).1 = 2 + bonus ϵ σ b) ∧
    (∀ S : Alloc 2 m, ¬ IsGood z S → welfare (hardProfile z ϵ σ) S.1 ≤ 1 + 16 * ϵ) ∧
    opt (hardProfile z ϵ σ) = 2 + 16 * ϵ ∧
    (∀ S : Alloc 2 m, 16 * ϵ / (codeLength m : ℝ) * (hammingDist (decode z S) σ : ℝ) ≤
      opt (hardProfile z ϵ σ) - welfare (hardProfile z ϵ σ) S.1) ∧
    (∀ S : Alloc 2 m, ¬ IsGood z S → 1 ≤ opt (hardProfile z ϵ σ) - welfare (hardProfile z ϵ σ) S.1) := by
  have hg : ∀ b, welfare (hardProfile z ϵ σ) (goodAlloc z b).1 = 2 + bonus ϵ σ b := by
    intro b
    rw [welfare, Fin.sum_univ_two]
    change hardValuation₁ z ϵ σ (codeBundle z b) + hardValuation₂ z (Finset.univ \ codeBundle z b) = _
    have hw : ∃ c, codeBundle z b = codeBundle z c := ⟨b, rfl⟩
    have hw' : ∃ c, Finset.univ \ codeBundle z c ⊆ Finset.univ \ codeBundle z b := ⟨b, Finset.Subset.refl _⟩
    simp only [hardValuation₁, bundle_card, lt_self_iff_false, if_false, dif_pos hw,
      ← bundle_inj hz hw.choose_spec, hardValuation₂, if_pos hw']
    ring
  have hbad : ∀ S : Alloc 2 m, ¬ IsGood z S → welfare (hardProfile z ϵ σ) S.1 ≤ 1 + 16 * ϵ := by
    intro S hS
    rw [welfare, Fin.sum_univ_two]
    change hardValuation₁ z ϵ σ (S.1 0) + hardValuation₂ z (S.1 1) ≤ _
    unfold hardValuation₂
    split
    · next h =>
        obtain ⟨b, hb⟩ := h
        have dis := Finset.disjoint_left.mp (S.2 0 1 (by decide))
        have sub : S.1 0 ⊆ codeBundle z b := by
          intro j hj
          by_contra hn
          exact dis hj (hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩))
        have hlt : (S.1 0).card < pairCount m := by
          by_contra! hge
          have e : S.1 0 = codeBundle z b := Finset.eq_of_subset_of_card_le sub (by rwa [bundle_card])
          have e' : S.1 1 = Finset.univ \ codeBundle z b := by
            apply Finset.Subset.antisymm _ hb
            intro j hj
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hj' => dis (by rwa [e]) hj⟩
          apply hS
          refine ⟨b, Subtype.ext (funext ?_)⟩
          intro j
          fin_cases j
          · exact e
          · exact e'
        rw [hardValuation₁, if_pos hlt]
        linarith
    · rw [add_zero]
      unfold hardValuation₁
      split
      · linarith
      split
      · exact le_rfl
      split
      · exact add_le_add_right (bonus_le hm h0 σ _) _
      · linarith
  have ho : opt (hardProfile z ϵ σ) = 2 + 16 * ϵ := by
    apply le_antisymm
    · apply Finset.sup'_le; intro S _
      by_cases h : IsGood z S
      · obtain ⟨b,rfl⟩ := h
        rw [hg]
        exact add_le_add_right (bonus_le hm h0 σ _) _
      · linarith [hbad S h]
    · have h := Finset.le_sup' (f := fun S : Alloc 2 m => welfare (hardProfile z ϵ σ) S.1)
          (Finset.mem_univ (goodAlloc z σ))
      simp only [hg, bonus_exact hm, hammingDist_self, Nat.cast_zero, mul_zero, sub_zero] at h
      exact h
  refine ⟨hg, hbad, ho, ?_, ?_⟩
  · intro S
    rw [ho]
    by_cases h : IsGood z S
    · rw [decode, dif_pos h]
      have h' := hg h.choose
      rw [← h.choose_spec, bonus_exact hm] at h'
      linarith
    · have hh := bonus_nn h0 σ (decode z S)
      rw [bonus_exact hm] at hh
      linarith [hbad S h]
  · intro S hs
    rw [ho]
    linarith [hbad S hs]

private theorem valid_hard {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) {ϵ : ℝ} (h0 : 0 < ϵ) (σ : Code m) :
    IsProfile (hardProfile z ϵ σ) := by
  have hr : 0 < pairCount m := by unfold pairCount; omega
  intro i
  fin_cases i
  · change IsValuation (hardValuation₁ z ϵ σ)
    constructor
    · simp [IsNormalized, hardValuation₁, hr]
    · intro A B hAB
      by_cases h : A = B
      · rw [h]
      have hlt := Finset.card_lt_card (show A ⊂ B from ⟨hAB, fun hn => h (Finset.Subset.antisymm hAB hn)⟩)
      by_cases ha : A.card < pairCount m
      · rw [hardValuation₁, if_pos ha]
        unfold hardValuation₁
        split
        · exact le_rfl
        split
        · positivity
        split
        · exact add_nonneg zero_le_one (bonus_nn h0 σ _)
        · exact zero_le_one
      · have hb : pairCount m < B.card := by omega
        rw [hardValuation₁, if_neg ha, hardValuation₁, if_neg (not_lt_of_ge hb.le), if_pos hb]
        split
        · exact le_rfl
        split
        · exact add_le_add_right (bonus_le hm h0 σ _) _
        · linarith
  · change IsValuation (hardValuation₂ z)
    constructor
    · have hn : ¬ ∃ b, Finset.univ \ codeBundle z b ⊆ (∅ : Finset (Fin m)) := by
        rintro ⟨b,hb⟩
        have hh := Finset.card_le_card hb
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          bundle_card, Finset.card_empty] at hh
        unfold pairCount at hh
        omega
      exact if_neg hn
    · intro A B hAB
      unfold hardValuation₂
      split
      · next h =>
          obtain ⟨b,hb⟩ := h
          rw [if_pos (show ∃ b, Finset.univ \ codeBundle z b ⊆ B from ⟨b,hb.trans hAB⟩)]
      · split <;> norm_num

private theorem claim_4_18 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) (σ : Code m) :
    ∑ S, (if IsGood z S then 0 else P (hardProfile z ϵ σ) S) ≤ 3 * ϵ ∧
      ∑ l, decodeError z (P (hardProfile z ϵ σ)) σ l ≤ 3 * (codeLength m : ℝ) / 16 := by
  let v := hardProfile z ϵ σ
  have hv : IsProfile v := valid_hard hm z h0 σ
  obtain ⟨hp,hmass⟩ := hP v hv
  obtain ⟨_,_,ho,hdec,hbad⟩ := observation_4_17 hm z hz h0 h1 σ
  change opt v = _ at ho
  have hloss : ∑ S : Alloc 2 m, P v S * (opt v - welfare v S.1) ≤ 3 * ϵ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    have h := happ v hv
    unfold expectedWelfare at h
    rw [ho] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 h0.le]
  constructor
  · apply le_trans _ hloss
    apply Finset.sum_le_sum
    intro S _
    split
    · apply mul_nonneg (hp S)
      apply sub_nonneg.mpr
      exact Finset.le_sup' (f := fun T : Alloc 2 m => welfare v T.1) (Finset.mem_univ S)
    · next hS => exact le_mul_of_one_le_right (hp S) (hbad S hS)
  · have hk := length_pos hm
    have hc : 0 < 16 * ϵ / (codeLength m : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hc
    have he : 16 * ϵ / (codeLength m : ℝ) * (3 * (codeLength m : ℝ) / 16) = 3 * ϵ := by
      field_simp
    rw [he]
    apply le_trans _ hloss
    unfold decodeError
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change _ * ((hammingDist (decode z S) σ : ℝ) * P v S) ≤ _
    rw [← mul_assoc, mul_comm _ (P v S)]
    exact mul_le_mul_of_nonneg_left (hdec S) (hp S)

private theorem emd_ge {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (f g : Alloc n m → ℝ) (h : ∀ S T, f S + g T ≤ l1Dist S T) :
    (∑ S, p S * f S) + (∑ T, q T * g T) ≤ emd p q := by
  apply le_csInf
  · refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
    · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
    · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]
  · rintro _ ⟨γ, hγ, rfl⟩
    have hf : (∑ x : Alloc n m × Alloc n m, γ x * f x.1) = ∑ S, p S * f S := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul, hγ.2.1]
    have hg : (∑ x : Alloc n m × Alloc n m, γ x * g x.2) = ∑ T, q T * g T := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← Finset.sum_mul, hγ.2.2]
    rw [← hf, ← hg, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h _ _) (hγ.1 _)

private theorem separated {m : ℕ} {z : CodeMap m} (hz : IsCodeMap z) (b c : Code m) (hne : b ≠ c) :
    (pairCount m : ℝ) ≤ l1Dist (goodAlloc z b) (goodAlloc z c) := by
  let D := Finset.univ.filter fun l => z b l ≠ z c l
  let B := D.image (bitItem (z b))
  let C := D.image (bitItem (z c))
  have hB : ∀ j ∈ B, j ∈ codeBundle z b ∧ j ∉ codeBundle z c := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨item_in z b l, item_out z b c l (Finset.mem_filter.mp hl).2⟩
  have hC : ∀ j ∈ C, j ∈ codeBundle z c ∧ j ∉ codeBundle z b := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨item_in z c l, item_out z c b l (Finset.mem_filter.mp hl).2.symm⟩
  have hdis : Disjoint B C := Finset.disjoint_left.mpr fun j hj h => (hB j hj).2 (hC j h).1
  have hcard : (B ∪ C).card = hammingDist (z b) (z c) + hammingDist (z b) (z c) := by
    rw [Finset.card_union_of_disjoint hdis]
    unfold B C
    rw [Finset.card_image_of_injective _ (fun _ _ h => (bitItem_eq h).1),
      Finset.card_image_of_injective _ (fun _ _ h => (bitItem_eq h).1)]
    rfl
  have hrow : ∀ i : Fin 2, ((B ∪ C).card : ℝ) ≤
      ∑ j, |incidence (goodAlloc z b) i j - incidence (goodAlloc z c) i j| := by
    intro i
    calc
      _ = ∑ _j ∈ B ∪ C, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (B ∪ C)) (fun _ _ _ => abs_nonneg _))
        apply Finset.sum_le_sum
        intro j hj
        rcases Finset.mem_union.mp hj with hj|hj
        · obtain ⟨a,d⟩ := hB j hj
          fin_cases i <;> simp [incidence, goodAlloc, a, d]
        · obtain ⟨a,d⟩ := hC j hj
          fin_cases i <;> simp [incidence, goodAlloc, a, d]
  rw [l1Dist, Fin.sum_univ_two]
  rw [hcard, Nat.cast_add] at hrow
  linarith [hrow 0, hrow 1, hz b c hne]

private theorem claim_4_19 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) :
    ∃ (l : Fin (codeLength m)) (σ σ' : Code m), σ l ≠ σ' l ∧ (∀ j, j ≠ l → σ j = σ' j) ∧
      decodeError z (P (hardProfile z ϵ σ)) σ l + decodeError z (P (hardProfile z ϵ σ')) σ' l ≤ 3 / 8 := by
  classical
  let e := fun (l : Fin (codeLength m)) (σ : Code m) => decodeError z (P (hardProfile z ϵ σ)) σ l
  let flip := fun (l : Fin (codeLength m)) (σ : Code m) => Function.update σ l (!σ l)
  have invol : ∀ l, Function.Involutive (flip l) := by
    intro l σ
    simp [flip]
  have hf : ∀ l, ∑ σ, e l (flip l σ) = ∑ σ, e l σ := by
    intro l
    exact Equiv.sum_comp (Function.Involutive.toPerm (flip l) (invol l)) (e l)
  have hk : 0 < codeLength m := by exact_mod_cast length_pos hm
  letI : Nonempty (Fin (codeLength m)) := ⟨⟨0,hk⟩⟩
  by_contra hn
  have hstrict : ∀ l σ, (3 : ℝ) / 8 < e l σ + e l (flip l σ) := by
    intro l σ
    apply lt_of_not_ge
    intro h
    apply hn
    refine ⟨l, σ, flip l σ, ?_, ?_, h⟩
    · simp [flip]
    · intro j hj; simp [flip,hj]
  have hlt : (∑ _l : Fin (codeLength m), ∑ _σ : Code m, (3 : ℝ) / 8) <
      ∑ l, ∑ σ, (e l σ + e l (flip l σ)) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro l _
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    exact fun σ _ => hstrict l σ
  simp only [Finset.sum_add_distrib, hf] at hlt
  have ht : (∑ l, ∑ σ, e l σ) ≤ ∑ _σ : Code m, 3 * (codeLength m : ℝ) / 16 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun σ _ => (claim_4_18 hm z hz h0 h1 P hP happ σ).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht hlt
  linarith

private theorem claim_4_20 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) (l : Fin (codeLength m)) (σ σ' : Code m)
    (hne : σ l ≠ σ' l) (heq : ∀ j, j ≠ l → σ j = σ' j)
    (hsum : decodeError z (P (hardProfile z ϵ σ)) σ l + decodeError z (P (hardProfile z ϵ σ')) σ' l ≤ 3 / 8) :
    (pairCount m : ℝ) / 4 ≤ emd (P (hardProfile z ϵ σ)) (P (hardProfile z ϵ σ')) := by
  let p := fun τ => P (hardProfile z ϵ τ)
  let r := (pairCount m : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hp : ∀ τ, IsLaw (p τ) := fun τ => hP _ (valid_hard hm z h0 τ)
  let f := fun (τ : Code m) (S : Alloc 2 m) =>
    (if IsGood z S then (0 : ℝ) else 1) + (if decode z S l ≠ τ l then (1 : ℝ) else 0)
  have hf : ∀ τ, (∑ S, p τ S * f τ S) ≤ 3 * ϵ + decodeError z (p τ) τ l := by
    intro τ
    simp only [f, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib]
    exact add_le_add_left (claim_4_18 hm z hz h0 h1 P hP happ τ).1 _
  have hf0 : ∀ τ S, 0 ≤ f τ S := by intro τ S; unfold f; split_ifs <;> norm_num
  have hf1 : ∀ τ S, f τ S < 1 → IsGood z S ∧ decode z S l = τ l := by
    intro τ S
    unfold f
    split_ifs <;> norm_num <;> aesop
  have hd : ∀ S T, r - f σ S * r + -(f σ' T * r) ≤ l1Dist S T := by
    intro S T
    by_cases h : 1 ≤ f σ S + f σ' T
    · have hnn : 0 ≤ l1Dist S T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h hr]
    · obtain ⟨hs, hes⟩ := hf1 σ S (by linarith [hf0 σ' T])
      obtain ⟨ht, het⟩ := hf1 σ' T (by linarith [hf0 σ S])
      have dn : decode z S ≠ decode z T := fun he => hne (hes.symm.trans ((congrFun he l).trans het))
      have sep' := separated hz _ _ dn
      have gs : goodAlloc z (decode z S) = S := by rw [decode, dif_pos hs]; exact hs.choose_spec.symm
      have gt : goodAlloc z (decode z T) = T := by rw [decode, dif_pos ht]; exact ht.choose_spec.symm
      rw [gs,gt] at sep'
      apply le_trans _ sep'
      change _ ≤ r
      linarith [mul_nonneg (hf0 σ S) hr, mul_nonneg (hf0 σ' T) hr]
  apply le_trans _ (emd_ge (hp σ) (hp σ') (fun S => r - f σ S * r) (fun T => -(f σ' T * r)) hd)
  simp only [mul_sub, mul_neg, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, (hp σ).2, one_mul]
  change decodeError z (p σ) σ l + decodeError z (p σ') σ' l ≤ _ at hsum
  have h : (∑ S, p σ S * f σ S) + (∑ T, p σ' T * f σ' T) ≤ 3 / 4 := by
    linarith [hf σ, hf σ']
  change r / 4 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h hr]

private theorem ld_same {x : ℝ} (hx : 0 ≤ x) : ld x x = 0 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, ld]
  · simp [ld, h.ne', h]

private theorem ld_bound {x y d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : 0 ≤ d) (hxy : x - y ≤ d) (hyx : y - x ≤ d) : ld x y ≤ ENNReal.ofReal d := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  simp only [ld, xp.ne', false_and, xp, yp, and_self, if_false, if_true]
  apply ENNReal.ofReal_le_ofReal
  have h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → a - b ≤ d → Real.log (a / b) ≤ d := by
    intro a b ha hb hab
    have hap : 0 < a := by linarith
    have hbp : 0 < b := by linarith
    apply (Real.log_le_sub_one_of_pos (div_pos hap hbp)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hbp]
    nlinarith
  apply abs_le.mpr
  refine ⟨?_, h x y hx hy hxy⟩
  have ht := h y x hy hx hyx
  rw [Real.log_div yp.ne' xp.ne'] at ht
  rw [Real.log_div xp.ne' yp.ne']
  linarith

private theorem claim_4_16 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16) (σ σ' : Code m) (l : Fin (codeLength m))
    (hne : σ l ≠ σ' l) (heq : ∀ j, j ≠ l → σ j = σ' j) :
    profileDist (hardProfile z ϵ σ) (hardProfile z ϵ σ') ≤
      ENNReal.ofReal (16 * ϵ / (codeLength m : ℝ)) := by
  have hpos : 0 ≤ 16 * ϵ / (codeLength m : ℝ) := by positivity
  have hham : hammingDist σ σ' = 1 := by
    unfold hammingDist
    have h : (Finset.univ.filter fun j => σ j ≠ σ' j) = {l} := by
      ext j
      by_cases hj : j = l
      · simp [hj, hne]
      · simp [hj, heq j hj]
    rw [h, Finset.card_singleton]
  have hz2 : deltaI (hardProfile z ϵ σ) (hardProfile z ϵ σ') 1 ≤ 0 := by
    apply iSup_le; intro B; apply iSup_le; intro _
    change ld (hardValuation₂ z B) (hardValuation₂ z B) ≤ 0
    exact (ld_same (by unfold hardValuation₂; split <;> norm_num)).le
  rw [profileDist, Fin.sum_univ_two, le_antisymm hz2 bot_le, add_zero]
  apply iSup_le; intro B; apply iSup_le; intro _
  change ld (hardValuation₁ z ϵ σ B) (hardValuation₁ z ϵ σ' B) ≤ _
  unfold hardValuation₁
  split
  · rw [ld_same le_rfl]; exact bot_le
  split
  · rw [ld_same (by positivity)]; exact bot_le
  split
  · next h =>
      let b := h.choose
      have h1' : (hammingDist b σ : ℝ) ≤ hammingDist b σ' + (1 : ℝ) := by
        exact_mod_cast (show hammingDist b σ ≤ hammingDist b σ' + 1 by
          simpa only [hammingDist_comm σ' σ, hham] using hammingDist_triangle b σ' σ)
      have h2' : (hammingDist b σ' : ℝ) ≤ hammingDist b σ + (1 : ℝ) := by
        exact_mod_cast (show hammingDist b σ' ≤ hammingDist b σ + 1 by
          simpa only [hham] using hammingDist_triangle b σ σ')
      apply ld_bound (le_add_of_nonneg_right (bonus_nn h0 σ b))
        (le_add_of_nonneg_right (bonus_nn h0 σ' b)) hpos
      · unfold bonus; nlinarith [mul_le_mul_of_nonneg_left h2' hpos]
      · unfold bonus; nlinarith [mul_le_mul_of_nonneg_left h1' hpos]
  · rw [ld_same zero_le_one]; exact bot_le

private theorem claim_4_21 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) (K : ℝ) (hK : IsLipschitz P K) :
    (pairCount m : ℝ) * (codeLength m : ℝ) / (64 * ϵ) ≤ K := by
  obtain ⟨l,σ,σ',hne,heq,hsum⟩ := claim_4_19 hm z hz h0 h1 P hP happ
  have hup := claim_4_16 hm z hz h0 h1 σ σ' l hne heq
  have hlow := claim_4_20 hm z hz h0 h1 P hP happ l σ σ' hne heq hsum
  have hfin := ne_of_lt (lt_of_le_of_lt hup ENNReal.ofReal_lt_top)
  have hdist := hK _ _ (valid_hard hm z h0 σ) (valid_hard hm z h0 σ') hfin
  have hr : 0 < (pairCount m : ℝ) := by exact_mod_cast (show 0 < pairCount m by unfold pairCount; omega)
  have hk := length_pos hm
  have hK0 : 0 ≤ K := by
    by_contra! hneg
    have hn := le_trans hlow hdist
    exact (not_lt_of_ge (le_trans hn (mul_nonpos_of_nonpos_of_nonneg hneg.le ENNReal.toReal_nonneg))) (by positivity)
  have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * ϵ / (codeLength m : ℝ))] at hm'
  have h := hlow.trans (hdist.trans (mul_le_mul_of_nonneg_left hm' hK0))
  field_simp at h ⊢
  linarith

private theorem weight_sum {r : ℕ} (x : Fin r → Bool) :
    ∑ y : Fin r → Bool, (3 : ℝ) ^ (r - hammingDist x y) = 4 ^ r := by
  let f := fun i b => if x i = b then (3 : ℝ) else 1
  have hs : ∀ i, ∑ b, f i b = 4 := by
    intro i
    cases h : x i <;> norm_num [Fintype.sum_bool, f, h]
  have ht : ∀ y : Fin r → Bool, (3 : ℝ) ^ (r - hammingDist x y) = ∏ i, f i (y i) := by
    intro y
    have he : (Finset.univ.filter (fun i => x i = y i)).card = r - hammingDist x y := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = y i)
      rw [Finset.card_univ, Fintype.card_fin] at h
      unfold hammingDist
      exact Nat.eq_sub_of_add_eq h
    simp only [f, ← Finset.prod_filter, Finset.prod_const, he]
  simp only [ht, ← Fintype.prod_sum f, hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem weight_lb {m d : ℕ} (hd : (d : ℝ) ≤ (pairCount m : ℝ) / 4) :
    (2 : ℝ) ^ (codeLength m) * 2 ^ (pairCount m) ≤ 3 ^ (pairCount m - d) := by
  have hd' : d ≤ pairCount m := by
    exact_mod_cast (show (d : ℝ) ≤ pairCount m by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hg : 0 ≤ entropyGap := by linarith [gap_lower]
  have hk : (codeLength m : ℝ) ≤ entropyGap * (pairCount m : ℝ) := Nat.floor_le (by positivity)
  have hl := mul_le_mul_of_nonneg_right hk (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_right hd (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub hd']
  linarith [congrArg (fun t : ℝ => t * (pairCount m : ℝ)) gap_eq]

private theorem make_code (m : ℕ) : ∃ z : CodeMap m, IsCodeMap z := by
  classical
  let r := pairCount m
  let sep := fun S : Finset (Fin r → Bool) =>
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (r : ℝ) / 4 < (hammingDist x y : ℝ)
  let A := Finset.univ.filter sep
  have ha : A.Nonempty := ⟨∅, by simp [A,sep]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image A Finset.card ha
  have hs := (Finset.mem_filter.mp hS).2
  have cover : ∀ y : Fin r → Bool, ∃ x ∈ S, (hammingDist x y : ℝ) ≤ (r : ℝ) / 4 := by
    intro y
    by_contra! hn
    have hnot : y ∉ S := by
      intro hy
      have h := hn y hy
      rw [hammingDist_self, Nat.cast_zero] at h
      exact (not_lt_of_ge (by positivity)) h
    have hi : insert y S ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha'|ha' <;> rcases Finset.mem_insert.mp hb with hb'|hb'
      · exact (hab (ha'.trans hb'.symm)).elim
      · rw [ha', hammingDist_comm]; exact hn b hb'
      · rw [hb']; exact hn a ha'
      · exact hs a ha' b hb' hab
    simpa [Finset.card_insert_of_notMem hnot] using hmax (insert y S) hi
  have hc : (2 : ℝ)^codeLength m ≤ S.card := by
    have ht : (∑ _y : Fin r → Bool, (2 : ℝ)^codeLength m * 2^r) ≤
        ∑ y : Fin r → Bool, ∑ x ∈ S, (3 : ℝ) ^ (r - hammingDist x y) := by
      apply Finset.sum_le_sum
      intro y _
      obtain ⟨x,hx,hxy⟩ := cover y
      exact (weight_lb (m := m) hxy).trans (Finset.single_le_sum (f := fun x => (3 : ℝ) ^ (r - hammingDist x y))
        (fun _ _ => by positivity) hx)
    rw [Finset.sum_comm (s := Finset.univ) (t := S)] at ht
    simp only [weight_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at ht
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (4 : ℝ)^r)
    rw [show (4 : ℝ)^r = 2^r * 2^r by rw [← mul_pow]; norm_num] at ht ⊢
    linarith
  have he : Fintype.card (Code m) ≤ Fintype.card (↥S) := by
    simp only [Code, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨fun b => (e b).val, ?_⟩
  intro b c hbc
  exact hs _ (e b).property _ (e c).property (fun h => hbc (e.injective (Subtype.ext h)))

private theorem theorem_4_12 :
    0 < entropyGap ∧ ∀ (m : ℕ), 32 ≤ m → ∀ ϵ : ℝ, 0 < ϵ → ϵ ≤ 1 / 16 →
      ∀ P : Profile 2 m → Alloc 2 m → ℝ, (∀ v, IsProfile v → IsLaw (P v)) → IsApprox P (1 - ϵ) →
        ∀ K : ℝ, IsLipschitz P K → entropyGap * (m : ℝ) ^ 2 / (1152 * ϵ) ≤ K := by
  have hg : 0 < entropyGap := by linarith [gap_lower]
  refine ⟨hg, ?_⟩
  intro m hm ϵ h0 h1 P hP happ K hK
  obtain ⟨z,hz⟩ := make_code m
  apply le_trans _ (claim_4_21 hm z hz h0 h1 P hP happ K hK)
  have hr : (m : ℝ) ≤ 3 * (pairCount m : ℝ) := by
    exact_mod_cast (show m ≤ 3 * pairCount m by unfold pairCount; omega)
  have hm' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hr 2
  have ha := mul_le_mul_of_nonneg_left hm' hg.le
  have hb := mul_le_mul_of_nonneg_left (length_bound hm).2 (Nat.cast_nonneg (α := ℝ) (pairCount m))
  field_simp
  linarith

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem costs_ne {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    Set.Nonempty {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
  · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
  · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]

private theorem activeSum {n q : ℕ} {R : Type} [AddCommMonoid R] (hqn : q ≤ n) (f : Fin n → R)
    (hf : ∀ i : Fin n, q ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ i : Fin q, f (Fin.castLE hqn i) := by
  let e := Fin.castLE hqn
  have hi : Function.Injective e := fun i j h => Fin.ext (congrArg (@Fin.val n) h)
  rw [← Finset.sum_image hi.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  apply hf
  by_contra! hl
  exact h (Finset.mem_image.mpr ⟨⟨i.val,hl⟩,Finset.mem_univ _,rfl⟩)

private noncomputable def pushMass {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (b : B) := ∑ a, if f a = b then p a else 0

private theorem pushSum {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (g : B → ℝ) :
    (∑ b, pushMass f p b * g b) = ∑ a, p a * g (f a) := by
  simp only [pushMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem pushNN {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (b : B) : 0 ≤ pushMass f p b :=
  Finset.sum_nonneg fun a _ => by split <;> simp [hp]

private theorem pushLaw {n m : ℕ} {p : Alloc n m → ℝ} (hp : IsLaw p) (f : Alloc n m → Alloc 2 m) :
    IsLaw (pushMass f p) := by
  refine ⟨pushNN f hp.1, ?_⟩
  simpa [hp.2] using pushSum f p (fun _ => 1)

private theorem pushEMD {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (f : Alloc n m → Alloc 2 m) (hf : ∀ S T, l1Dist (f S) (f T) ≤ l1Dist S T) :
    emd (pushMass f p) (pushMass f q) ≤ emd p q := by
  apply le_csInf (costs_ne hp hq)
  rintro _ ⟨γ,hγ,rfl⟩
  let F := fun x : Alloc n m × Alloc n m => (f x.1, f x.2)
  let γ' := pushMass F γ
  have hγ' : IsCoupling (pushMass f p) (pushMass f q) γ' := by
    refine ⟨pushNN F hγ.1, ?_, ?_⟩
    · intro S
      have h := pushSum F γ (fun x => if x.1 = S then 1 else 0)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
      simp only [F, ← Finset.sum_mul] at h
      simpa [γ', pushMass, F, mul_ite, hγ.2.1] using h
    · intro T
      have h := pushSum F γ (fun x => if x.2 = T then 1 else 0)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_comm (s := (Finset.univ : Finset (Alloc n m)))] at h
      simp only [F, ← Finset.sum_mul] at h
      simpa [γ', pushMass, F, mul_ite, hγ.2.2] using h
  apply le_trans (csInf_le (costs_nonneg _ _) ⟨γ',hγ',rfl⟩)
  unfold couplingCost γ'
  rw [pushSum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf _ _) (hγ.1 _)

private def pad {m n : ℕ} (v : Profile 2 m) : Profile n m :=
  fun i => if h : i.val < 2 then v ⟨i.val,h⟩ else fun _ => 0

private theorem valid_pad {m n : ℕ} {v : Profile 2 m} (hv : IsProfile v) : IsProfile (pad v : Profile n m) := by
  intro i
  unfold pad
  split
  · exact hv _
  · exact ⟨rfl, fun _ _ _ => le_rfl⟩

private def proj {n m : ℕ} (hn : 2 ≤ n) (T : Alloc n m) : Alloc 2 m :=
  ⟨fun i => T.1 (Fin.castLE hn i), fun _ _ h => T.2 _ _ (fun he => h (Fin.ext (congrArg (@Fin.val n) he)))⟩

private theorem pad_welfare {n m : ℕ} (hn : 2 ≤ n) (v : Profile 2 m) (T : Alloc n m) :
    welfare (pad v) T.1 = welfare v (proj hn T).1 := by
  rw [welfare, activeSum hn]
  · apply Finset.sum_congr rfl
    intro i _
    simp [pad, proj, i.isLt]
  · intro i hi
    simp [pad, not_lt_of_ge hi]

private theorem pad_opt {n m : ℕ} (hn : 2 ≤ n) (v : Profile 2 m) :
    opt (pad v : Profile n m) = opt v := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro T _
    rw [pad_welfare hn]
    exact Finset.le_sup' (f := fun S : Alloc 2 m => welfare v S.1) (Finset.mem_univ _)
  · apply Finset.sup'_le
    intro S _
    let T : Alloc n m := ⟨fun i => if hi : i.val < 2 then S.1 ⟨i.val,hi⟩ else ∅, by
      intro i j h
      dsimp only
      split_ifs
      · exact S.2 _ _ (fun he => h (Fin.ext (congrArg (@Fin.val 2) he)))
      all_goals simp⟩
    have he : proj hn T = S := by
      apply Subtype.ext
      funext i
      change (if hi : i.val < 2 then S.1 ⟨i.val,hi⟩ else ∅) = S.1 i
      rw [dif_pos i.isLt]
    have ht := Finset.le_sup' (f := fun T : Alloc n m => welfare (pad v) T.1) (Finset.mem_univ T)
    rw [pad_welfare hn, he] at ht
    exact ht

private theorem pad_dist {n m : ℕ} (hn : 2 ≤ n) (v w : Profile 2 m) :
    profileDist (pad v : Profile n m) (pad w) = profileDist v w := by
  rw [profileDist, activeSum hn]
  · apply Finset.sum_congr rfl
    intro i _
    simp [deltaI, pad, i.isLt]
  · intro i hi
    simp [deltaI, pad, not_lt_of_ge hi, ld]

private theorem proj_dist {n m : ℕ} (hn : 2 ≤ n) (S T : Alloc n m) :
    l1Dist (proj hn S) (proj hn T) ≤ l1Dist S T := by
  let e := Fin.castLE hn
  have hi : Function.Injective e := fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)
  let f := fun i => ∑ j, |incidence S i j - incidence T i j|
  change ∑ i : Fin 2, f (e i) ≤ ∑ i, f i
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ (Finset.univ.image e))
    (fun i _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Finset.sum_image hi.injOn] at h
  exact h

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 32 ≤ m) (ϵ : ℝ) (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile n m → Alloc n m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v)) (happ : IsApprox P (1 - ϵ))
    (K : ℝ) (hK : IsLipschitz P K) : entropyGap * (m : ℝ) ^ 2 / (1152 * ϵ) ≤ K := by
  let Q := fun v : Profile 2 m => pushMass (proj hn) (P (pad v))
  refine theorem_4_12.2 m hm ϵ h0 h1 Q ?law ?approx K ?lip
  case lip =>
    intro v w hv hw hfin
    have hf := pad_dist hn v w
    have h := hK _ _ (valid_pad hv) (valid_pad hw) (by rwa [hf])
    rw [hf] at h
    exact (pushEMD (hP _ (valid_pad hv)) (hP _ (valid_pad hw)) _ (proj_dist hn)).trans h
  case law =>
    intro v hv
    exact pushLaw (hP _ (valid_pad hv)) _
  case approx =>
    intro v hv
    have h := happ _ (valid_pad hv)
    rw [pad_opt hn] at h
    unfold expectedWelfare Q
    rw [pushSum]
    simp only [expectedWelfare, pad_welfare hn] at h
    exact h
