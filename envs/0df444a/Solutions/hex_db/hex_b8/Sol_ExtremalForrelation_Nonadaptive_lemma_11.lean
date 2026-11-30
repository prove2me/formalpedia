-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:15.595717+00:00
-- url     : https://prove2.me/submissions/83e16c82-1e75-445a-8603-8b370f25b182

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_09.hex_f0.Thm_ExtremalForrelation_Nonadaptive_lemma_10

open Classical

namespace ExtremalForrelation.Nonadaptive.Lemma11Aux
open ExtremalForrelation.Nonadaptive

/-- The edge set `T_σ = {(i, σ i) : i ∈ I}` of a bijection `σ : I ≃ J`. -/
noncomputable def Tsig {n : ℕ} {K : Submodule (ZMod 2) (V n)} (I : Finset (V n ⧸ K))
    (J : Finset (V n ⧸ orth K)) (σ : I ≃ J) : Finset ((V n ⧸ K) × (V n ⧸ orth K)) :=
  Finset.univ.image (fun i : I => ((i : V n ⧸ K), ((σ i : J) : V n ⧸ orth K)))

lemma Tsig_card {n : ℕ} {K : Submodule (ZMod 2) (V n)} (I : Finset (V n ⧸ K))
    (J : Finset (V n ⧸ orth K)) (σ : I ≃ J) : (Tsig I J σ).card = I.card := by
  unfold Tsig
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_coe]
  intro a b hab
  exact Subtype.ext (congrArg Prod.fst hab)

lemma Tsig_sub {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (I : Finset (V n ⧸ K)) (J : Finset (V n ⧸ orth K)) (hI : I ⊆ Fset Q K)
    (hJ : J ⊆ Gset Q K) (σ : I ≃ J) : Tsig I J σ ⊆ Fset Q K ×ˢ Gset Q K := by
  intro e he
  unfold Tsig at he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_product.mpr ⟨hI i.2, hJ (σ i).2⟩

lemma Tsig_pm {n : ℕ} {K : Submodule (ZMod 2) (V n)} (I : Finset (V n ⧸ K))
    (J : Finset (V n ⧸ orth K)) (σ : I ≃ J) : IsPartialMatching (Tsig I J σ) := by
  intro e he e' he'
  unfold Tsig at he he'
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp he'
  simp only
  rw [← Subtype.ext_iff, ← Subtype.ext_iff]
  exact ⟨fun h => by rw [h], fun h => σ.injective h⟩

/-- `matchProb` is stated over the coerced functions; compare with the equiv-level count. -/
lemma matchProb_le_equiv {n : ℕ} {K : Submodule (ZMod 2) (V n)}
    (H : V n ⧸ K → V n ⧸ orth K → Prop) (I : Finset (V n ⧸ K)) (J : Finset (V n ⧸ orth K)) :
    matchProb H I J ≤
      (((PMs H).filter (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => I.image π = J)).card : ℝ) /
        (PMs H).card := by
  unfold matchProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (do let a ← PMs H; pure ⇑a : Finset (V n ⧸ K → V n ⧸ orth K)).filter
      (fun π : V n ⧸ K → V n ⧸ orth K => I.image π = J) ⊆
      ((PMs H).filter (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => I.image π = J)).image
        (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => (⇑π : V n ⧸ K → V n ⧸ orth K)) := by
    intro f hf
    simp only [Finset.mem_filter] at hf
    obtain ⟨hf1, hf2⟩ := hf
    simp only [Finset.mem_image, Finset.mem_filter]
    simp at hf1
    obtain ⟨a, ha, rfl⟩ := hf1
    exact ⟨a, ⟨ha, hf2⟩, rfl⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Union bound: `p_{I,J}(H) ≤ k! c^k`. -/
lemma matchProb_le {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r) (hgood : IsGood Q r K)
    (τ : Transcript Q) (hτ : 0 < rhoK Q K τ)
    (hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 2 ^ (r + 3))
    (I : Finset (V n ⧸ K)) (J : Finset (V n ⧸ orth K)) (hI : I ⊆ Fset Q K)
    (hJ : J ⊆ Gset Q K) (hIJ : I.card = J.card) :
    matchProb (pinGraph Q K τ) I J ≤
      (I.card.factorial : ℝ) * ((4 : ℝ) ^ (r + 1) / 2 ^ (n / 2)) ^ I.card := by
  set P := PMs (pinGraph Q K τ) with hP
  set c := (4 : ℝ) ^ (r + 1) / 2 ^ (n / 2) with hc
  have hsub : P.filter (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => I.image π = J) ⊆
      (Finset.univ : Finset (I ≃ J)).biUnion
        (fun σ => P.filter (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => Tsig I J σ ⊆ Eset Q K π)) := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    obtain ⟨hπP, himg⟩ := hπ
    have hto : ∀ i : I, π i ∈ J := fun i => by
      rw [← himg]; exact Finset.mem_image_of_mem π i.2
    have hinv : ∀ j : J, π.symm j ∈ I := fun j => by
      have hj : (j : V n ⧸ orth K) ∈ I.image π := by rw [himg]; exact j.2
      obtain ⟨i, hi, hij⟩ := Finset.mem_image.mp hj
      rw [← hij, Equiv.symm_apply_apply]; exact hi
    let σ : I ≃ J :=
      { toFun := fun i => ⟨π i, hto i⟩
        invFun := fun j => ⟨π.symm j, hinv j⟩
        left_inv := fun i => by ext; simp
        right_inv := fun j => by ext; simp }
    rw [Finset.mem_biUnion]
    refine ⟨σ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hπP, ?_⟩⟩
    intro e he
    unfold Tsig at he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    unfold Eset
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hI i.2, hJ (hto i)⟩, rfl⟩
  have hcard : (((P.filter (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => I.image π = J)).card : ℕ) : ℝ) ≤
      ∑ σ : I ≃ J, (((P.filter (fun π => Tsig I J σ ⊆ Eset Q K π)).card : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine (matchProb_le_equiv _ I J).trans ?_
  rw [← hP]
  calc (((P.filter (fun π : (V n ⧸ K) ≃ (V n ⧸ orth K) => I.image π = J)).card : ℕ) : ℝ) / P.card
      ≤ (∑ σ : I ≃ J, (((P.filter (fun π => Tsig I J σ ⊆ Eset Q K π)).card : ℕ) : ℝ)) /
          P.card := div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ σ : I ≃ J, (((P.filter (fun π => Tsig I J σ ⊆ Eset Q K π)).card : ℕ) : ℝ) /
          P.card := Finset.sum_div _ _ _
    _ ≤ ∑ _σ : I ≃ J, c ^ I.card := by
        apply Finset.sum_le_sum
        intro σ _
        have := ExtremalForrelation.Nonadaptive.lemma_10 hn Q K hK r hr hgood τ hτ hq
          (Tsig I J σ) (Tsig_sub Q K I J hI hJ σ) (Tsig_pm I J σ)
        rw [Tsig_card] at this
        exact this
    _ = (I.card.factorial : ℝ) * c ^ I.card := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hI' : Fintype.card I = Fintype.card J := by
          rw [Fintype.card_coe, Fintype.card_coe, hIJ]
        rw [Fintype.card_equiv (Fintype.equivOfCardEq hI'), Fintype.card_coe]

lemma choose_mul_le (l k : ℕ) : ((l.choose k : ℝ) * k.factorial) ≤ (l : ℝ) ^ k := by
  have h1 : l.choose k * k.factorial ≤ l ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow l k
  exact_mod_cast h1

lemma geom_bound (β : ℝ) (h0 : 0 ≤ β) (h1 : β < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then β ^ k else 0) ≤ β / (1 - β) := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_add]
  rw [Finset.sum_congr rfl (g := fun k => β ^ k)]
  · have := geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) h0 h1
    simpa using this
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [if_pos hk.1]

end ExtremalForrelation.Nonadaptive.Lemma11Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma11Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r) (hgood : IsGood Q r K)
    (τ : Transcript Q) (hτ : 0 < rhoK Q K τ)
    (hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 2 ^ (r + 3))
    (hβ : ((Fset Q K).card : ℝ) * (Gset Q K).card * ((4 : ℝ) ^ (r + 1) / 2 ^ (n / 2)) ^ 2 < 1) :
    sumSqMatchProb Q K (pinGraph Q K τ) ≤
      ((Fset Q K).card : ℝ) * (Gset Q K).card * ((4 : ℝ) ^ (r + 1) / 2 ^ (n / 2)) ^ 2 /
        (1 - ((Fset Q K).card : ℝ) * (Gset Q K).card * ((4 : ℝ) ^ (r + 1) / 2 ^ (n / 2)) ^ 2) := by
  set c := (4 : ℝ) ^ (r + 1) / 2 ^ (n / 2) with hc
  set f := (Fset Q K).card with hf
  set g := (Gset Q K).card with hg
  set β := (f : ℝ) * g * c ^ 2 with hβdef
  have hc0 : 0 ≤ c := by positivity
  have hβ0 : 0 ≤ β := by positivity
  let a : ℕ → ℝ := fun k => ((k.factorial : ℝ) * c ^ k) ^ 2
  -- Step 1: termwise bound
  have step1 : sumSqMatchProb Q K (pinGraph Q K τ) ≤
      ∑ I ∈ (Fset Q K).powerset, ∑ J ∈ (Gset Q K).powerset,
        (if 1 ≤ I.card ∧ I.card = J.card then a I.card else 0) := by
    unfold sumSqMatchProb
    apply Finset.sum_le_sum
    intro I hI
    apply Finset.sum_le_sum
    intro J hJ
    split_ifs with h
    · have hp := matchProb_le hn Q K hK r hr hgood τ hτ hq I J (Finset.mem_powerset.mp hI)
        (Finset.mem_powerset.mp hJ) h.2
      have hp0 : 0 ≤ matchProb (pinGraph Q K τ) I J := by unfold matchProb; positivity
      exact pow_le_pow_left₀ hp0 hp 2
    · exact le_rfl
  -- Step 2: count by cardinalities
  have step2 : ∑ I ∈ (Fset Q K).powerset, ∑ J ∈ (Gset Q K).powerset,
        (if 1 ≤ I.card ∧ I.card = J.card then a I.card else 0) =
      ∑ k ∈ Finset.range (f + 1), (f.choose k : ℝ) *
        ∑ m ∈ Finset.range (g + 1), (g.choose m : ℝ) *
          (if 1 ≤ k ∧ k = m then a k else 0) := by
    rw [Finset.sum_congr rfl (g := fun I => ∑ m ∈ Finset.range (g + 1), (g.choose m : ℝ) *
          (if 1 ≤ I.card ∧ I.card = m then a I.card else 0))]
    · exact (Finset.sum_powerset_apply_card (fun k => ∑ m ∈ Finset.range (g + 1),
        (g.choose m : ℝ) * (if 1 ≤ k ∧ k = m then a k else 0))).trans
        (Finset.sum_congr rfl fun k _ => nsmul_eq_mul _ _)
    · intro I _
      exact (Finset.sum_powerset_apply_card (fun m => (if 1 ≤ I.card ∧ I.card = m then
        a I.card else 0))).trans (Finset.sum_congr rfl fun k _ => nsmul_eq_mul _ _)
  -- Step 3: bound each `k`-term by `β^k`
  have step3 : ∀ k ∈ Finset.range (f + 1), (f.choose k : ℝ) *
        ∑ m ∈ Finset.range (g + 1), (g.choose m : ℝ) *
          (if 1 ≤ k ∧ k = m then a k else 0) ≤ (if 1 ≤ k then β ^ k else 0) := by
    intro k _
    rw [Finset.mul_sum]
    calc ∑ m ∈ Finset.range (g + 1), (f.choose k : ℝ) * ((g.choose m : ℝ) *
          (if 1 ≤ k ∧ k = m then a k else 0))
        ≤ ∑ m ∈ Finset.range (g + 1), (if k = m then (if 1 ≤ k then β ^ k else 0) else 0) := by
          apply Finset.sum_le_sum
          intro m _
          by_cases hkm : k = m
          · subst hkm
            by_cases hk1 : 1 ≤ k
            · simp only [hk1, true_and, if_true]
              have e1 := choose_mul_le f k
              have e2 := choose_mul_le g k
              have : (f.choose k : ℝ) * ((g.choose k : ℝ) * a k) =
                  ((f.choose k : ℝ) * k.factorial) * ((g.choose k : ℝ) * k.factorial) *
                    (c ^ k) ^ 2 := by simp only [a]; ring
              rw [this, hβdef, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k, pow_mul]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul e1 e2 (by positivity) (by positivity)
            · simp [hk1]
          · simp [hkm]
      _ ≤ (if 1 ≤ k then β ^ k else 0) := by
          rw [Finset.sum_ite_eq]
          split_ifs <;> first | exact le_rfl | positivity
  calc sumSqMatchProb Q K (pinGraph Q K τ) ≤ _ := step1
    _ = _ := step2
    _ ≤ ∑ k ∈ Finset.range (f + 1), (if 1 ≤ k then β ^ k else 0) := Finset.sum_le_sum step3
    _ ≤ β / (1 - β) := geom_bound β hβ0 hβ f
