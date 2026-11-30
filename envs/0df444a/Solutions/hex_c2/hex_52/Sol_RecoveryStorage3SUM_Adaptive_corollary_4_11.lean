-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.corollary_4_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:27:10.281733+00:00
-- url     : https://prove2.me/submissions/8787fcb2-2e1e-4765-acd0-b122bf686ad9

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws
import Theorems.hex_fb.hex_a8.Thm_RecoveryStorage3SUM_Adaptive_pass_rate
import Theorems.hex_25.hex_e6.Thm_RecoveryStorage3SUM_Adaptive_lemma_4_6
import Theorems.hex_f3.hex_e5.Thm_RecoveryStorage3SUM_Adaptive_isolation_prob
import Theorems.hex_b2.hex_3f.Thm_RecoveryStorage3SUM_Adaptive_clean_prob
import Theorems.hex_8d.hex_f0.Thm_RecoveryStorage3SUM_Adaptive_recover_of_good
import Theorems.hex_50.hex_7d.Thm_RecoveryStorage3SUM_Adaptive_binom_tail

set_option autoImplicit false

namespace RS3_U411
open RecoveryStorage3SUM.Adaptive
open MeasureTheory

lemma u_mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma u_part_subset {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

lemma u_residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

lemma u_mem_partPairs_iff {X B : Finset ℤ} (a b : ℤ) :
    (a, b) ∈ partPairs X B ↔ a ∈ X ∧ b ∈ B := by
  unfold partPairs
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

lemma u_length_partPairs (X B : Finset ℤ) : (partPairs X B).length = X.card * B.card := by
  unfold partPairs
  rw [List.length_flatMap]
  simp only [List.length_map, Finset.length_sort]
  rw [List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul]

lemma u_disc {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (c : ℤ) (hp : 0 < run.p)
    (hsize : ∀ k i, (part (run.π k) i).card * B.card ≤ 2 * run.p)
    (hinv : ∀ k i, CorrectInverter (2 * run.p) (paddedMap (part (run.π k) i) B R run.p) (inv k i))
    (hiso : ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (run.π k) i ∧
        ∀ ab' ∈ unmarkedClass A B R run.p (residue run.p c), ab'.1 ∈ part (run.π k) i → ab'.1 = ab.1) :
    ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c),
      ab.1 ∈ discovered B R run inv (residue run.p c) := by
  classical
  set r := residue run.p c with hrdef
  have hr : r < run.p := u_residue_lt run.p hp c
  set M := unmarkedClass A B R run.p r with hMdef
  intro ab hab
  obtain ⟨k, i, hai, hisol⟩ := hiso ab hab
  have habM := hab
  simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product] at habM
  obtain ⟨⟨_, hbB⟩, hres, hunm⟩ := habM
  set X := part (run.π k) i with hX
  have hmemP : (ab.1, ab.2) ∈ partPairs X B := (u_mem_partPairs_iff _ _).2 ⟨hai, hbB⟩
  obtain ⟨x₀, hx₀, hget⟩ := List.getElem_of_mem hmemP
  have hx₀2 : x₀ < 2 * run.p := by
    have h1 := u_length_partPairs X B
    have h2 : X.card * B.card ≤ 2 * run.p := hsize k i
    omega
  have hG₀ : paddedMap X B R run.p x₀ = r := by
    unfold paddedMap
    rw [List.getElem?_eq_getElem hx₀, hget]
    simp [hunm, hres]
  have hI := hinv k i r (by omega)
  unfold InvertsAt at hI
  revert hI
  rcases hq : inv k i r with _ | x
  · intro hI; exact absurd hG₀ (hI x₀ hx₀2)
  · intro hI
    obtain ⟨_, hGx⟩ := hI
    have hcase : ∃ ab', (partPairs X B)[x]? = some ab' ∧ ab'.1 + ab'.2 ∉ markedSet R B ∧
        residue run.p (ab'.1 + ab'.2) = r := by
      unfold paddedMap at hGx
      revert hGx
      rcases hpp : (partPairs X B)[x]? with _ | ab'
      · intro h; simp only at h; omega
      · intro h
        simp only at h
        split_ifs at h with hm
        · omega
        · exact ⟨ab', rfl, hm, h⟩
    obtain ⟨ab', hpp, hm', hres'⟩ := hcase
    have hab'mem : ab' ∈ partPairs X B := List.mem_of_getElem? hpp
    obtain ⟨h1, h2⟩ := u_mem_partPairs hab'mem
    have hab'M : ab' ∈ M := by
      simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨u_part_subset _ _ h1, h2⟩, hres', hm'⟩
    have heq : ab'.1 = ab.1 := hisol ab' hab'M h1
    unfold discovered
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨k, i, ?_⟩
    rw [hq]
    simp only
    have hG' : paddedMap (part (run.π k) i) B R run.p x = r := hGx
    rw [if_pos hG']
    rw [show (partPairs (part (run.π k) i) B)[x]? = some ab' from hpp]
    simp [heq]

lemma u_padded_selfmap (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) :
    IsSelfMap (2 * p) (paddedMap X B R p) := by
  intro x _
  unfold paddedMap
  have h1 : x % p < p := Nat.mod_lt _ hp
  split
  · split_ifs
    all_goals first
      | omega
      | exact lt_of_lt_of_le (u_residue_lt p hp _) (by omega : p ≤ 2 * p)
  · omega

section CL
open Classical

lemma unifProb_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ unifProb S E := by
  unfold unifProb; positivity

lemma unifProb_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    unifProb S E ≤ unifProb S F := by
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩)

lemma unifProb_union {α ι : Type*} (S : Finset α) (T : Finset ι) (E : ι → α → Prop) :
    unifProb S (fun x => ∃ i ∈ T, E i x) ≤ ∑ i ∈ T, unifProb S (E i) := by
  unfold unifProb
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := T.biUnion (fun i => S.filter (E i))) ?_)) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hx ⊢
    obtain ⟨hxS, i, hi, he⟩ := hx
    exact ⟨i, hi, hxS, he⟩
  · exact_mod_cast Finset.card_biUnion_le

lemma unifProb_sub {α : Type*} (S T : Finset α) (hST : S ⊆ T) (E : α → Prop) (c : ℝ)
    (hT : (T.card : ℝ) ≤ c * S.card) (hS : S.Nonempty) : unifProb S E ≤ c * unifProb T E := by
  unfold unifProb
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0:ℝ) < T.card := by exact_mod_cast (hS.mono hST).card_pos
  have h1 : ((S.filter E).card : ℝ) ≤ (T.filter E).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hST)
  have h0 : (0:ℝ) ≤ ((T.filter E).card : ℝ) / T.card := by positivity
  rw [div_le_iff₀ hSpos]
  calc ((S.filter E).card : ℝ) ≤ (T.filter E).card := h1
    _ = ((T.filter E).card / T.card) * T.card := by field_simp
    _ ≤ ((T.filter E).card / T.card) * (c * S.card) := mul_le_mul_of_nonneg_left hT h0
    _ = c * ((T.filter E).card / T.card) * S.card := by ring

lemma unifProb_prod_fst {α β : Type*} (s : Finset α) (t : Finset β) (P : α → Prop)
    (ht : t.Nonempty) : unifProb (s ×ˢ t) (fun x => P x.1) = unifProb s P := by
  unfold unifProb
  have hc : ((s ×ˢ t).filter fun x => P x.1).card = (s.filter P).card * t.card := by
    rw [← Finset.card_product]; congr 1; ext x; simp [and_assoc, and_comm, and_left_comm]
  rw [hc, Finset.card_product]
  have : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  push_cast
  rw [mul_div_mul_right _ _ this.ne']

/-- Probability that an accepted attempt is not clean for `c`. -/
lemma accepted_notclean (H κ : ℕ) (δ : ℝ) (cK : ℕ) (C : ℝ) (A B R : Finset ℤ) (c : ℤ)
    (hne : (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).Nonempty)
    (hcard : ((attemptSpace A δ (logCount cK A.card) (numParts A.card δ)).card : ℝ) ≤
        2 * ((passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ)).card : ℝ))
    (hcl : unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) ≤ C) :
    unifProb (passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ))
      (fun x => ¬ CleanFor B R x.1 c) ≤ 2 * C := by
  have hsub : passingAttempts A B R δ (logCount cK A.card) (numParts A.card δ) ⊆
      attemptSpace A δ (logCount cK A.card) (numParts A.card δ) := by
    unfold passingAttempts; exact Finset.filter_subset _ _
  have h1 := unifProb_sub _ _ hsub (fun x => ¬ CleanFor B R x.1 c) 2 hcard hne
  have htne : (partitionsSpace A (logCount cK A.card) (numParts A.card δ)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have hx' := hsub hx
    unfold attemptSpace at hx'
    exact ⟨x.2, (Finset.mem_product.1 hx').2⟩
  have h2 : unifProb (attemptSpace A δ (logCount cK A.card) (numParts A.card δ))
      (fun x => ¬ CleanFor B R x.1 c) = unifProb (primeSpace A.card δ) (fun p => ¬ CleanFor B R p c) := by
    unfold attemptSpace
    exact unifProb_prod_fst _ _ (fun p => ¬ CleanFor B R p c) htne
  rw [h2] at h1
  linarith

lemma exists_large (C D : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    1 ≤ Real.log n ∧ 8 * C / Real.log n ^ 2 ≤ Real.exp (-(2 * D)) := by
  set K₀ : ℝ := max 1 (8 * C * Real.exp (2 * D)) with hK₀
  refine ⟨⌈Real.exp K₀⌉₊, fun n hn => ?_⟩
  have hn' : Real.exp K₀ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hlog : K₀ ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos K₀) hn'
    rwa [Real.log_exp] at this
  have h1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlog
  refine ⟨h1, ?_⟩
  have hl2 : Real.log n ≤ Real.log n ^ 2 := by nlinarith
  have hpos : 0 < Real.log n ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  have hE : 8 * C ≤ Real.exp (-(2 * D)) * Real.log n := by
    have h3 : 8 * C * Real.exp (2 * D) ≤ Real.log n := le_trans (le_max_right _ _) hlog
    have h4 : Real.exp (-(2 * D)) * Real.exp (2 * D) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-(2 * D)) := Real.exp_pos _
    calc 8 * C = 8 * C * Real.exp (2 * D) * Real.exp (-(2 * D)) := by
          rw [mul_assoc (8 * C), mul_comm (Real.exp (2 * D)), h4, mul_one]
      _ ≤ Real.log n * Real.exp (-(2 * D)) := mul_le_mul_of_nonneg_right h3 h5.le
      _ = Real.exp (-(2 * D)) * Real.log n := by ring
  calc 8 * C ≤ Real.exp (-(2 * D)) * Real.log n := hE
    _ ≤ Real.exp (-(2 * D)) * Real.log n ^ 2 :=
        mul_le_mul_of_nonneg_left hl2 (Real.exp_pos _).le

/-- `x^k ≤ n^{-D}` when `x ≤ exp(-2D)` and `2k ≥ log n`. -/
lemma pow_le_rpow (x D : ℝ) (k n : ℕ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp (-(2 * D))) (hD : 0 ≤ D)
    (hn : 1 ≤ n) (hk : Real.log n ≤ 2 * k) : x ^ k ≤ (n : ℝ) ^ (-D) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hnpos]
  calc x ^ k ≤ Real.exp (-(2 * D)) ^ k := pow_le_pow_left₀ hx0 hx k
    _ = Real.exp (-(2 * D) * k) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log n * -D) := by
        apply Real.exp_le_exp.2
        nlinarith

lemma unifProb_sub' {α : Type*} (S T : Finset α) (hST : S ⊆ T) (E : α → Prop) (c : ℝ) (hc : 0 ≤ c)
    (hT : (T.card : ℝ) ≤ c * S.card) : unifProb S E ≤ c * unifProb T E := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp only [unifProb, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg hc (unifProb_nonneg _ _)
  · exact unifProb_sub S T hST E c hT hS

lemma unifProb_false {α : Type*} (S : Finset α) (E : α → Prop) (h : ∀ x ∈ S, ¬ E x) :
    unifProb S E = 0 := by
  unfold unifProb
  rw [Finset.filter_eq_empty_iff.2 h]
  simp

lemma unifProb_or {α : Type*} (S : Finset α) (E F : α → Prop) :
    unifProb S (fun x => E x ∨ F x) ≤ unifProb S E + unifProb S F := by
  unfold unifProb
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := S.filter E ∪ S.filter F) ?_)) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  · exact_mod_cast Finset.card_union_le _ _

lemma unifProb_prod_le {α β : Type*} (s : Finset α) (t : Finset β) (E : α → β → Prop) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a ∈ s, unifProb t (E a) ≤ ε) :
    unifProb (s ×ˢ t) (fun x => E x.1 x.2) ≤ ε := by
  rcases t.eq_empty_or_nonempty with ht | ht
  · subst ht; simp [unifProb, hε]
  have htpos : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hcard : ((s ×ˢ t).filter fun x => E x.1 x.2).card = ∑ a ∈ s, (t.filter (E a)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hle : ∀ a ∈ s, ((t.filter (E a)).card : ℝ) ≤ ε * t.card := by
    intro a ha
    have := h a ha
    unfold unifProb at this
    rwa [div_le_iff₀ htpos] at this
  unfold unifProb
  rw [hcard, Finset.card_product]
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs; simp [hε]
  have hspos : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ (by positivity)]
  push_cast
  calc (∑ a ∈ s, ((t.filter (E a)).card : ℝ)) ≤ ∑ _a ∈ s, ε * t.card := Finset.sum_le_sum hle
    _ = ε * (s.card * t.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma unifAvg_le {α : Type*} (S : Finset α) (f : α → ℝ) (bad : α → Prop) (a : ℝ) (ha : 0 ≤ a)
    (h1 : ∀ x ∈ S, f x ≤ 1 + a) (h2 : ∀ x ∈ S, ¬ bad x → f x ≤ a) :
    unifAvg S f ≤ unifProb S bad + a := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp [unifAvg, unifProb, ha]
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold unifAvg unifProb
  rw [← Finset.sum_filter_add_sum_filter_not S bad f]
  have hA : ∑ x ∈ S.filter bad, f x ≤ (S.filter bad).card * (1 + a) := by
    have := Finset.sum_le_sum (s := S.filter bad) (g := fun _ => 1 + a)
      (fun x hx => h1 x (Finset.mem_filter.1 hx).1)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hB : ∑ x ∈ S.filter (fun x => ¬ bad x), f x ≤ (S.filter (fun x => ¬ bad x)).card * a := by
    have := Finset.sum_le_sum (s := S.filter (fun x => ¬ bad x)) (g := fun _ => a)
      (fun x hx => h2 x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hc := Finset.card_filter_add_card_filter_not (s := S) bad
  have hc' : ((S.filter bad).card : ℝ) + (S.filter (fun x => ¬ bad x)).card = S.card := by
    exact_mod_cast hc
  have hid : ((S.filter bad).card : ℝ) * (1 + a) + (S.filter (fun x => ¬ bad x)).card * a =
      (S.filter bad).card + a * S.card := by rw [← hc']; ring
  rw [div_le_iff₀ hSpos, add_mul, div_mul_cancel₀ _ hSpos.ne']
  linarith

/-- If `P(¬E)`, bounded through `F`, is at most `1/2`, then `E` keeps half of `P`. -/
lemma card_half {α : Type*} (P : Finset α) (E : α → Prop) [DecidablePred E] (F : α → Prop)
    (hF : ∀ x ∈ P, ¬ E x → F x) (h : unifProb P F ≤ 1 / 2) :
    (P.card : ℝ) ≤ 2 * (P.filter E).card := by
  have h1 : P.card ≤ (P.filter E).card + (P.filter F).card := by
    refine le_trans (Finset.card_le_card (t := P.filter E ∪ P.filter F) ?_) (Finset.card_union_le _ _)
    intro x hx
    by_cases hE : E x
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, hE⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hF x hx hE⟩)
  rcases P.eq_empty_or_nonempty with hP | hP
  · subst hP; simp
  have hPpos : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  have h2 : ((P.filter F).card : ℝ) ≤ P.card / 2 := by
    unfold unifProb at h
    rw [div_le_iff₀ hPpos] at h
    linarith
  have h1' : (P.card : ℝ) ≤ (P.filter E).card + (P.filter F).card := by exact_mod_cast h1
  linarith

lemma inv_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (build : ι → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hlaw : InverterLaw μ build η)
    (N : ι → ℕ) (f : ι → ℕ → ℕ) (hf : ∀ i, IsSelfMap (N i) (f i)) :
    μ.real {ω | ∃ i, ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} ≤
      (Fintype.card ι : ℝ) * η := by
  have hset : {ω | ∃ i, ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} =
      ⋃ i, {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} := by
    ext ω; simp
  rw [hset]
  refine le_trans (measureReal_iUnion_fintype_le _) ?_
  have : ∀ i, μ.real {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} ≤ η := fun i =>
    ENNReal.toReal_le_of_le_ofReal hη (hlaw i (N i) (f i) (hf i))
  calc ∑ i, μ.real {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)}
        ≤ ∑ _i : ι, η := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]

lemma run_inv_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ)
    (build : Fin K × Fin L → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hlaw : InverterLaw μ build η) (x : ℕ × (Fin K → A → Fin L)) (hp : 0 < x.1) :
    μ.real {ω | ¬ ∀ k i, CorrectInverter (2 * x.1) (paddedMap (part (x.2 k) i) B R x.1)
      (runInverters B R build (toRun x) ω k i)} ≤ (K : ℝ) * L * η := by
  have h := inv_union μ build η hη hlaw (fun _ => 2 * x.1)
    (fun ki => paddedMap (part (x.2 ki.1) ki.2) B R x.1)
    (fun _ => u_padded_selfmap _ _ _ _ hp)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  push Not at hω
  obtain ⟨k, i, hki⟩ := hω
  exact ⟨(k, i), hki⟩

lemma exists_large1 (C D : ℝ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    1 ≤ Real.log n ∧ C / Real.log n ≤ Real.exp (-(2 * D)) := by
  set K₀ : ℝ := max 1 (C * Real.exp (2 * D)) with hK₀
  refine ⟨⌈Real.exp K₀⌉₊, fun n hn => ?_⟩
  have hn' : Real.exp K₀ ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hlog : K₀ ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos K₀) hn'
    rwa [Real.log_exp] at this
  have h1 : 1 ≤ Real.log n := le_trans (le_max_left _ _) hlog
  refine ⟨h1, ?_⟩
  have hpos : 0 < Real.log n := by linarith
  rw [div_le_iff₀ hpos]
  have h3 : C * Real.exp (2 * D) ≤ Real.log n := le_trans (le_max_right _ _) hlog
  have h4 : Real.exp (-(2 * D)) * Real.exp (2 * D) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 : 0 < Real.exp (-(2 * D)) := Real.exp_pos _
  calc C = C * Real.exp (2 * D) * Real.exp (-(2 * D)) := by
        rw [mul_assoc C, mul_comm (Real.exp (2 * D)), h4, mul_one]
    _ ≤ Real.log n * Real.exp (-(2 * D)) := mul_le_mul_of_nonneg_right h3 h5.le
    _ = Real.exp (-(2 * D)) * Real.log n := by ring

lemma log_ge_one (n : ℕ) (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma tau_ge_one (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ₀ : 0 ≤ δ) : 1 ≤ heavyThreshold n δ := by
  unfold heavyThreshold
  have h1 : 1 ≤ (n:ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hδ₀
  have h2 := log_ge_one n hn
  have h3 : 1 ≤ Real.log n ^ 2 := one_le_pow₀ h2
  nlinarith

lemma tau_le (n : ℕ) (hn : 3 ≤ n) (δ : ℝ) (hδ₁ : δ < 1) : heavyThreshold n δ ≤ (n:ℝ) ^ 3 := by
  unfold heavyThreshold
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : (n:ℝ) ^ δ ≤ n := by
    calc (n:ℝ) ^ δ ≤ (n:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hδ₁.le
      _ = n := Real.rpow_one _
  have h2 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < n); linarith
  have h3 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h4 : 0 ≤ (n:ℝ) ^ δ := by positivity
  have h5 : Real.log n ^ 2 ≤ (n:ℝ) ^ 2 := pow_le_pow_left₀ h3 h2 2
  calc (n:ℝ) ^ δ * Real.log n ^ 2 ≤ n * (n:ℝ) ^ 2 := mul_le_mul h1 h5 (by positivity) (by linarith)
    _ = (n:ℝ) ^ 3 := by ring

lemma att_facts (A : Finset ℤ) (δ : ℝ) (K L : ℕ) (x : ℕ × (Fin K → A → Fin L))
    (hx : x ∈ attemptSpace A δ K L) :
    primeLow A.card δ ≤ x.1 ∧ Nat.Prime x.1 ∧ ∀ k, IsBalanced (x.2 k) := by
  unfold attemptSpace primeSpace partitionsSpace balancedSpace at hx
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, Fintype.mem_piFinset,
    Finset.mem_univ, true_and] at hx
  exact ⟨hx.1.1.1, hx.1.2, hx.2⟩

lemma part_size (A B : Finset ℤ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (hn : 3 ≤ A.card)
    (hB : B.card = A.card) (p : ℕ) (hp : primeLow A.card δ ≤ p)
    (π : A → Fin (numParts A.card δ)) (hπ : IsBalanced π) (i : Fin (numParts A.card δ)) :
    (part π i).card * B.card ≤ 2 * p := by
  have hτ := tau_ge_one A.card hn δ hδ₀
  have hL6 : 6 * heavyThreshold A.card δ ≤ (numParts A.card δ : ℝ) := Nat.le_ceil _
  have hLpos : (0:ℝ) < numParts A.card δ := by linarith
  have hpart : (part π i).card ≤ (A.card + numParts A.card δ - 1) / numParts A.card δ := (hπ i).2
  have hn0 : (0:ℝ) < A.card := by exact_mod_cast (by omega : 0 < A.card)
  have hpartR : ((part π i).card : ℝ) ≤ A.card / numParts A.card δ + 1 := by
    calc ((part π i).card : ℝ)
        ≤ (((A.card + numParts A.card δ - 1) / numParts A.card δ : ℕ) : ℝ) := by
          exact_mod_cast hpart
      _ ≤ ((A.card + numParts A.card δ - 1 : ℕ) : ℝ) / numParts A.card δ := Nat.cast_div_le
      _ ≤ ((A.card : ℝ) + numParts A.card δ) / numParts A.card δ := by
          gcongr
          have : A.card + numParts A.card δ - 1 ≤ A.card + numParts A.card δ := Nat.sub_le _ _
          exact_mod_cast this
      _ = A.card / numParts A.card δ + 1 := by field_simp
  have hnδ : (A.card:ℝ) ^ δ ≤ 6 * heavyThreshold A.card δ := by
    unfold heavyThreshold
    have := log_ge_one A.card hn
    have h0 : 0 ≤ (A.card:ℝ) ^ δ := by positivity
    have h3 : 1 ≤ Real.log A.card ^ 2 := one_le_pow₀ this
    nlinarith
  have hnpow : (0:ℝ) < (A.card:ℝ) ^ δ := by positivity
  have h2δ : (A.card:ℝ) ^ (2:ℝ) / (A.card:ℝ) ^ δ = (A.card:ℝ) ^ (2 - δ) := by
    rw [Real.rpow_sub hn0]
  have hn2 : (A.card:ℝ) ^ (2:ℝ) = A.card * A.card := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  have hfirst : (A.card:ℝ) * A.card / numParts A.card δ ≤ (A.card:ℝ) ^ (2 - δ) := by
    rw [← h2δ, hn2]
    exact div_le_div_of_nonneg_left (by positivity) hnpow (by linarith)
  have hn1 : (1:ℝ) ≤ A.card := by exact_mod_cast (by omega : 1 ≤ A.card)
  have hsecond : (A.card:ℝ) ≤ (A.card:ℝ) ^ (2 - δ) := by
    calc (A.card:ℝ) = (A.card:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (A.card:ℝ) ^ (2 - δ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hlog3 : 1 ≤ Real.log A.card ^ 3 := one_le_pow₀ (log_ge_one A.card hn)
  have hpl : (A.card:ℝ) ^ (2 - δ) * Real.log A.card ^ 3 ≤ primeLow A.card δ := Nat.le_ceil _
  have hpR : (primeLow A.card δ : ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : (0:ℝ) ≤ (A.card:ℝ) ^ (2 - δ) := by positivity
  have hgoal : ((part π i).card : ℝ) * (B.card : ℝ) ≤ 2 * p := by
    rw [hB]
    calc ((part π i).card : ℝ) * A.card ≤ (A.card / numParts A.card δ + 1) * A.card :=
          mul_le_mul_of_nonneg_right hpartR hn0.le
      _ = A.card * A.card / numParts A.card δ + A.card := by ring
      _ ≤ (A.card:ℝ) ^ (2 - δ) + (A.card:ℝ) ^ (2 - δ) := add_le_add hfirst hsecond
      _ ≤ 2 * ((A.card:ℝ) ^ (2 - δ) * Real.log A.card ^ 3) := by nlinarith
      _ ≤ 2 * p := by linarith
  exact_mod_cast hgoal

noncomputable def Fset (A B R : Finset ℤ) (p : ℕ) (c : ℤ) : Finset A :=
  A.attach.filter fun a => ∃ b, (a.1, b) ∈ unmarkedClass A B R p (residue p c)

def Iso {K L : ℕ} (A B R : Finset ℤ) (p : ℕ) (c : ℤ) (πs : Fin K → A → Fin L) : Prop :=
  ∀ a ∈ Fset A B R p c, ∃ k : Fin K, ∀ a' ∈ Fset A B R p c, a' ≠ a → πs k a' ≠ πs k a

lemma Fset_card (A B R : Finset ℤ) (p : ℕ) (c : ℤ) :
    (Fset A B R p c).card ≤ (unmarkedClass A B R p (residue p c)).card := by
  calc (Fset A B R p c).card = ((Fset A B R p c).map (Function.Embedding.subtype _)).card :=
        (Finset.card_map _).symm
    _ ≤ ((unmarkedClass A B R p (residue p c)).image Prod.fst).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_map, Fset, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coe_subtype] at ha
        obtain ⟨x, ⟨b, hb⟩, rfl⟩ := ha
        exact Finset.mem_image.2 ⟨(x.1, b), hb, rfl⟩
    _ ≤ _ := Finset.card_image_le

lemma iso_hiso (A B R : Finset ℤ) (p : ℕ) (c : ℤ) {K L : ℕ} (πs : Fin K → A → Fin L)
    (h : Iso A B R p c πs) :
    ∀ ab ∈ unmarkedClass A B R p (residue p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (πs k) i ∧
        ∀ ab' ∈ unmarkedClass A B R p (residue p c), ab'.1 ∈ part (πs k) i → ab'.1 = ab.1 := by
  intro ab hab
  have haA : ab.1 ∈ A := by
    unfold unmarkedClass at hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    exact hab.1.1
  set a : A := ⟨ab.1, haA⟩ with hadef
  have haF : a ∈ Fset A B R p c := by
    simp only [Fset, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨ab.2, hab⟩
  obtain ⟨k, hk⟩ := h a haF
  refine ⟨k, πs k a, ?_, ?_⟩
  · unfold part
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨a, rfl, rfl⟩
  · intro ab' hab' hpart
    unfold part at hpart
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hpart
    obtain ⟨x, hx, hxv⟩ := hpart
    have hxF : x ∈ Fset A B R p c := by
      simp only [Fset, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨ab'.2, by rw [hxv]; exact hab'⟩
    by_contra hne
    have hxa : x ≠ a := by
      intro hxa
      apply hne
      rw [← hxv, hxa]
    exact hk x hxF hxa hx

lemma iso_prob (A B R : Finset ℤ) (p : ℕ) (c : ℤ) (K L : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hL : 6 * τ ≤ L)
    (hM : ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤ 2 * τ) :
    unifProb (partitionsSpace A K L) (fun πs => ¬ Iso A B R p c πs) ≤ 2 * τ * ((1:ℝ) / 3) ^ K := by
  have hF : ((Fset A B R p c).card : ℝ) ≤ 2 * τ :=
    le_trans (by exact_mod_cast Fset_card A B R p c) hM
  have hLpos : (0:ℝ) < L := by linarith
  refine le_trans (unifProb_mono _ _ (fun πs => ∃ a ∈ Fset A B R p c, ∀ k : Fin K,
      ∃ a' ∈ Fset A B R p c, a' ≠ a ∧ πs k a' = πs k a) ?_) ?_
  · intro πs _ h
    unfold Iso at h
    push Not at h
    exact h
  refine le_trans (isolation_prob A K L (Fset A B R p c)) ?_
  have hq : ((Fset A B R p c).card : ℝ) / L ≤ 1 / 3 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hq0 : 0 ≤ ((Fset A B R p c).card : ℝ) / L := by positivity
  exact mul_le_mul hF (pow_le_pow_left₀ hq0 hq K) (by positivity) (by linarith)

lemma att_iso (A B R : Finset ℤ) (δ : ℝ) (c : ℤ) (K L : ℕ) (τ : ℝ) (hτ : 0 < τ)
    (hL : 6 * τ ≤ L) :
    unifProb (attemptSpace A δ K L) (fun x =>
      ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * τ ∧ ¬ Iso A B R x.1 c x.2) ≤
      2 * τ * ((1:ℝ) / 3) ^ K := by
  unfold attemptSpace
  refine unifProb_prod_le _ _ (fun p πs =>
    ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤ 2 * τ ∧ ¬ Iso A B R p c πs) _
    (by positivity) (fun p _ => ?_)
  by_cases hs : ((unmarkedClass A B R p (residue p c)).card : ℝ) ≤ 2 * τ
  · exact le_trans (unifProb_mono _ _ _ (fun πs _ h => h.2)) (iso_prob A B R p c K L τ hτ hL hs)
  · rw [unifProb_false _ _ (fun πs _ h => hs h.1)]; positivity

lemma decay (n K cK : ℕ) (hn : 1 ≤ n) (hK : (cK:ℝ) * Real.log n ≤ K) :
    ((1:ℝ) / 3) ^ K ≤ (n:ℝ) ^ (-(cK:ℝ)) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have he : (1:ℝ) / 3 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    have := Real.exp_one_lt_d9
    exact inv_anti₀ (Real.exp_pos 1) (by linarith)
  rw [Real.rpow_def_of_pos hnpos]
  calc ((1:ℝ) / 3) ^ K ≤ Real.exp (-1) ^ K := pow_le_pow_left₀ (by norm_num) he K
    _ = Real.exp (-(K:ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log n * -(cK:ℝ)) := Real.exp_le_exp.2 (by linarith)

lemma decay_d (n cK : ℕ) (d : ℝ) (hn : 8 ≤ n) (hcK : d + 4 ≤ (cK:ℝ)) :
    8 * (n:ℝ) ^ 3 * (n:ℝ) ^ (-(cK:ℝ)) ≤ (n:ℝ) ^ (-d) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0:ℝ) < n := by linarith
  have h3 : (n:ℝ) ^ 3 = (n:ℝ) ^ ((3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
  rw [h3, mul_assoc, ← Real.rpow_add hnpos]
  have h1 : (n:ℝ) ^ (((3:ℕ):ℝ) + -(cK:ℝ)) ≤ (n:ℝ) ^ (-d + -1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have h2 : (n:ℝ) ^ (-d + -1) = (n:ℝ) ^ (-d) * (n:ℝ)⁻¹ := by
    rw [Real.rpow_add hnpos, Real.rpow_neg_one]
  have h8 : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) ^ (-d) := by positivity
  calc 8 * (n:ℝ) ^ (((3:ℕ):ℝ) + -(cK:ℝ)) ≤ 8 * ((n:ℝ) ^ (-d) * (n:ℝ)⁻¹) := by rw [← h2]; gcongr
    _ = (n:ℝ) ^ (-d) * (8 / n) := by ring
    _ ≤ (n:ℝ) ^ (-d) * 1 := by gcongr; rw [div_le_one hnpos]; exact h8
    _ = _ := mul_one _

/-- `n^3 n^{-cK} ≤ 1 / (2 log n)` once `cK ≥ 5`. -/
lemma decay_log (n cK : ℕ) (hn : 3 ≤ n) (hcK : 5 ≤ cK) :
    (n:ℝ) ^ 3 * (n:ℝ) ^ (-(cK:ℝ)) ≤ 1 / (2 * Real.log n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0:ℝ) < n := by linarith
  have hlog := log_ge_one n hn
  have h3 : (n:ℝ) ^ 3 = (n:ℝ) ^ ((3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
  rw [h3, ← Real.rpow_add hnpos]
  have hc : (5:ℝ) ≤ cK := by exact_mod_cast hcK
  have h1 : (n:ℝ) ^ (((3:ℕ):ℝ) + -(cK:ℝ)) ≤ (n:ℝ) ^ (-2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have h2 : (n:ℝ) ^ (-2:ℝ) = 1 / ((n:ℝ) ^ 2) := by
    rw [Real.rpow_neg hnpos.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, one_div]
  have hl : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hnpos
  have h4 : 2 * Real.log n ≤ (n:ℝ) ^ 2 := by nlinarith
  refine le_trans h1 ?_
  rw [h2]
  exact one_div_le_one_div_of_le (by positivity) h4

lemma Tcard_le (H κ n : ℕ) (hn4 : 3 * H * 2 ^ κ + 3 ≤ n) :
    ((Finset.Icc (-((H : ℤ) * ((n : ℤ) + 2) ^ κ)) ((H : ℤ) * ((n : ℤ) + 2) ^ κ)).card : ℝ) ≤
      (n : ℝ) ^ ((κ : ℝ) + 1) := by
  set M : ℤ := (H : ℤ) * ((n : ℤ) + 2) ^ κ with hM
  have hnpos1 : 1 ≤ n := by omega
  have hTc : (Finset.Icc (-M) M).card = (2 * M + 1).toNat := by
    rw [Int.card_Icc]; congr 1; ring
  have hM0 : 0 ≤ M := by positivity
  have hTc' : ((Finset.Icc (-M) M).card : ℝ) = 2 * (H : ℝ) * ((n : ℝ) + 2) ^ κ + 1 := by
    rw [hTc]
    have : ((2 * M + 1).toNat : ℤ) = 2 * M + 1 := Int.toNat_of_nonneg (by linarith)
    have h' : (((2 * M + 1).toNat : ℕ) : ℝ) = ((2 * M + 1 : ℤ) : ℝ) := by
      exact_mod_cast this
    rw [h', hM]; push_cast; ring
  rw [hTc', Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast]
  have hn2' : ((n : ℝ) + 2) ≤ 2 * n := by
    have : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  have hpow : ((n : ℝ) + 2) ^ κ ≤ (2:ℝ) ^ κ * (n : ℝ) ^ κ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn2' κ
  have hn4' : 3 * (H : ℝ) * 2 ^ κ + 3 ≤ n := by exact_mod_cast hn4
  have hnk : (1:ℝ) ≤ (n : ℝ) ^ κ := one_le_pow₀ (by exact_mod_cast hnpos1)
  have h2k0 : (0:ℝ) ≤ 2 ^ κ := by positivity
  have hH0 : (0:ℝ) ≤ H := by positivity
  calc 2 * (H : ℝ) * ((n : ℝ) + 2) ^ κ + 1 ≤ 2 * (H : ℝ) * ((2:ℝ) ^ κ * (n : ℝ) ^ κ) + 1 := by
        gcongr
    _ ≤ (3 * (H : ℝ) * 2 ^ κ + 3) * (n : ℝ) ^ κ := by nlinarith [mul_nonneg hH0 h2k0]
    _ ≤ (n : ℝ) ^ κ * n := by nlinarith

theorem main
(H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (d : ℝ) (hd : 0 < d) :
    ∃ cK₀ : ℕ, ∀ cK cJ : ℕ, cK₀ ≤ cK → 1 ≤ cJ → ∃ n₀ : ℕ, ∀ A B R : Finset ℤ,
      n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (build : Fin (logCount cJ A.card) × (Fin (logCount cK A.card) × Fin (numParts A.card δ)) →
          ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ)
        (η : ℝ), 0 ≤ η → InverterLaw μ build η →
        unifAvg (acceptedRuns A B R δ (logCount cJ A.card) (logCount cK A.card) (numParts A.card δ))
            (fun runs => μ.real {ω | ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
              ∃ j, CleanFor B R (runs j).1 c ∧
                recoverOutput B R (toRun (runs j))
                    (runInverters B R (fun kl => build (j, kl)) (toRun (runs j)) ω)
                    (numParts A.card δ) (residue (runs j).1 c) =
                  unmarkedClass A B R (runs j).1 (residue (runs j).1 c)}) ≤
          (A.card : ℝ) ^ (-d) +
            (logCount cJ A.card : ℝ) * (logCount cK A.card : ℝ) * (numParts A.card δ : ℝ) * η := by
  refine ⟨5, fun cK cJ hcK hcJ => ?_⟩
  have hcK1 : 1 ≤ cK := by omega
  obtain ⟨n₁, hpass⟩ := pass_rate H κ δ hδ₀ hδ₁ cK hcK1
  obtain ⟨C₂, n₂, hC₂, h46⟩ := lemma_4_6 H κ δ hδ₀ hδ₁ cK hcK1
  obtain ⟨C₁, n₄, hC₁, hclean⟩ := clean_prob H κ δ hδ₀ hδ₁
  set D : ℝ := d + κ + 2 with hD
  obtain ⟨n₃, hlarge⟩ := exists_large1 (2 * C₁ + C₂ + 2) D
  refine ⟨max (max n₁ n₂) (max n₃ (max n₄ (3 * H * 2 ^ κ + 8))), ?_⟩
  intro A B R hn hB hAb hBb hR hcov
  set n := A.card with hndef
  set J := logCount cJ n with hJ
  set K := logCount cK n with hK
  set L := numParts n δ with hL
  intro Ω _ μ _ build η hη hlaw
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n₄ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn5 : 3 * H * 2 ^ κ + 8 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn8 : 8 ≤ n := by omega
  have hnpos1 : 1 ≤ n := by omega
  obtain ⟨hlog1, hqsmall⟩ := hlarge n hn3
  have hlpos : 0 < Real.log n := by linarith
  obtain ⟨hne, hcard⟩ := hpass A B R hn1 hB hAb hBb hR hcov
  have hτ1 := tau_ge_one n (by omega) δ hδ₀
  have hτpos : (0:ℝ) < heavyThreshold n δ := by linarith
  have hL6 : 6 * heavyThreshold n δ ≤ (numParts n δ : ℝ) := Nat.le_ceil _
  set S := passingAttempts A B R δ K L with hS
  set M : ℤ := (H : ℤ) * ((n : ℤ) + 2) ^ κ with hM
  set T : Finset ℤ := Finset.Icc (-M) M with hT
  have hKL0 : (0:ℝ) ≤ (J : ℝ) * (K : ℝ) * (L : ℝ) * η := by positivity
  have hmemT : ∀ c : ℤ, PolyBounded H κ n c → c ∈ T := by
    intro c hc
    unfold PolyBounded at hc
    rw [hT, Finset.mem_Icc]
    constructor <;> [linarith [neg_abs_le c]; linarith [le_abs_self c]]
  have hPBT : ∀ c ∈ T, PolyBounded H κ n c := by
    intro c hc
    unfold PolyBounded
    rw [hT, Finset.mem_Icc] at hc
    exact abs_le.2 ⟨by linarith [hc.1], hc.2⟩
  have hSatt : ∀ x ∈ S, x ∈ attemptSpace A δ K L := by
    intro x hx; rw [hS] at hx; unfold passingAttempts at hx; exact (Finset.mem_filter.1 hx).1
  refine le_trans (unifAvg_le _ _ (fun runs => ∃ c ∈ T, ∀ j : Fin J,
      ¬ (CleanFor B R (runs j).1 c ∧
        ((unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
        Iso A B R (runs j).1 c (runs j).2)) _ hKL0 ?_ ?_) ?_
  · intro runs _
    have : μ.real {ω | ¬ ∀ c : ℤ, PolyBounded H κ n c →
              ∃ j, CleanFor B R (runs j).1 c ∧
                recoverOutput B R (toRun (runs j))
                    (runInverters B R (fun kl => build (j, kl)) (toRun (runs j)) ω)
                    L (residue (runs j).1 c) =
                  unmarkedClass A B R (runs j).1 (residue (runs j).1 c)} ≤ 1 := measureReal_le_one
    linarith
  · intro runs hruns hgood
    have hrunsP : ∀ j, runs j ∈ S := Fintype.mem_piFinset.1 hruns
    have hfacts : ∀ j, primeLow n δ ≤ (runs j).1 ∧ Nat.Prime (runs j).1 ∧
        ∀ k, IsBalanced ((runs j).2 k) := fun j => att_facts A δ K L (runs j) (hSatt _ (hrunsP j))
    have hU := inv_union μ build η hη hlaw (fun i => 2 * (runs i.1).1)
      (fun i => paddedMap (part ((runs i.1).2 i.2.1) i.2.2) B R (runs i.1).1)
      (fun i => u_padded_selfmap _ _ _ _ (hfacts i.1).2.1.pos)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hU
    refine le_trans (measureReal_mono ?_) (le_trans hU (le_of_eq (by ring)))
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hall
    push Not at hall
    apply hω
    intro c hc
    have hcT := hmemT c hc
    have hj : ∃ j : Fin J, CleanFor B R (runs j).1 c ∧
        ((unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
        Iso A B R (runs j).1 c (runs j).2 := by
      by_contra hno
      push Not at hno
      apply hgood
      refine ⟨c, hcT, fun j h => ?_⟩
      exact hno j h.1 h.2.1 h.2.2
    obtain ⟨j, hcl, hsmall, hiso⟩ := hj
    obtain ⟨hpl, hprime, hbal⟩ := hfacts j
    have hp : 0 < (runs j).1 := hprime.pos
    have hsize : ∀ k i, (part ((runs j).2 k) i).card * B.card ≤ 2 * (runs j).1 := fun k i =>
      part_size A B δ hδ₀ hδ₁ (by omega) hB (runs j).1 hpl ((runs j).2 k) (hbal k) i
    have hcap : 2 * (unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card ≤ L := by
      have : ((2 * (unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℕ) : ℝ) ≤ L := by
        push_cast; linarith
      exact_mod_cast this
    refine ⟨j, hcl, ?_⟩
    exact recover_of_good B R (toRun (runs j)) _ L c hp hsize (fun k i => hall (j, (k, i))) hcl hcap
      (iso_hiso A B R (runs j).1 c (runs j).2 hiso)
  · refine add_le_add ?_ le_rfl
    -- per-run failure probability
    have hq : ∀ c ∈ T, unifProb S (fun x => ¬ (CleanFor B R x.1 c ∧
        ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
        Iso A B R x.1 c x.2)) ≤ Real.exp (-(2 * D)) := by
      intro c hc
      have hcb := hPBT c hc
      have h46' := h46 A B R c hn2 hB hAb hBb hcb hR hcov
      have hcl := accepted_notclean H κ δ cK (C₁ / Real.log n ^ 2) A B R c hne hcard
        (hclean A B R c hn4 hB hAb hBb hcb hR)
      have hm := unifProb_mono S (fun x => ¬ (CleanFor B R x.1 c ∧
        ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
        Iso A B R x.1 c x.2)) (fun x => ¬ CleanFor B R x.1 c ∨
          (2 * heavyThreshold n δ < ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ∨
           (((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            ¬ Iso A B R x.1 c x.2))) (by
          intro x _ h
          by_cases h1 : CleanFor B R x.1 c
          · right
            by_cases h2 : ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ
            · exact Or.inr ⟨h2, fun h3 => h ⟨h1, h2, h3⟩⟩
            · exact Or.inl (lt_of_not_ge h2)
          · exact Or.inl h1)
      have ho1 := unifProb_or S (fun x => ¬ CleanFor B R x.1 c) (fun x =>
          2 * heavyThreshold n δ < ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ∨
           (((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            ¬ Iso A B R x.1 c x.2))
      have ho2 := unifProb_or S (fun x =>
          2 * heavyThreshold n δ < ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ)) (fun x =>
           ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            ¬ Iso A B R x.1 c x.2)
      have hsubS : S ⊆ attemptSpace A δ K L := fun x hx => hSatt x hx
      have hiS := unifProb_sub' S (attemptSpace A δ K L) hsubS (fun x =>
          ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            ¬ Iso A B R x.1 c x.2) 2 (by norm_num) hcard
      have hatt := att_iso A B R δ c K L (heavyThreshold n δ) hτpos hL6
      have hdec := decay n K cK hnpos1 (Nat.le_ceil _)
      have htau := tau_le n (by omega) δ hδ₁
      have hfin := decay_log n cK (by omega) hcK
      have h3pos : (0:ℝ) ≤ ((1:ℝ) / 3) ^ K := by positivity
      have hnpos : (0:ℝ) ≤ (n:ℝ) ^ (-(cK:ℝ)) := by positivity
      have hiso_small : 2 * heavyThreshold n δ * ((1:ℝ) / 3) ^ K ≤ 1 / Real.log n := by
        calc 2 * heavyThreshold n δ * ((1:ℝ) / 3) ^ K
            ≤ 2 * ((n:ℝ) ^ 3 * (n:ℝ) ^ (-(cK:ℝ))) := by
              rw [mul_assoc]; gcongr
          _ ≤ 2 * (1 / (2 * Real.log n)) := by gcongr
          _ = 1 / Real.log n := by field_simp
      have hl2 : C₁ / Real.log n ^ 2 ≤ C₁ / Real.log n := by
        apply div_le_div_of_nonneg_left hC₁.le hlpos; nlinarith
      have htot : (2 * C₁ + C₂ + 2) / Real.log n =
          2 * (C₁ / Real.log n) + C₂ / Real.log n + 2 * (1 / Real.log n) := by ring
      linarith [h46'.2]
    have hJlog : Real.log n ≤ J := by
      have h1 : Real.log n ≤ (cJ : ℝ) * Real.log n := by
        have : (1:ℝ) ≤ cJ := by exact_mod_cast hcJ
        nlinarith
      exact le_trans h1 (Nat.le_ceil _)
    have hev : ∀ runs ∈ acceptedRuns A B R δ J K L,
        (∃ c ∈ T, ∀ j : Fin J,
          ¬ (CleanFor B R (runs j).1 c ∧
            ((unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            Iso A B R (runs j).1 c (runs j).2)) →
        ∃ c ∈ T, J ≤ (Finset.univ.filter fun j : Fin J =>
          ¬ (CleanFor B R (runs j).1 c ∧
            ((unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            Iso A B R (runs j).1 c (runs j).2)).card := by
      intro runs _ ⟨c, hc, hall⟩
      refine ⟨c, hc, ?_⟩
      rw [Finset.filter_true_of_mem (fun j _ => hall j)]
      simp
    have hstep1 := unifProb_mono _ _ _ hev
    have hstep2 := unifProb_union (acceptedRuns A B R δ J K L) T
      (fun c runs => J ≤ (Finset.univ.filter fun j : Fin J =>
          ¬ (CleanFor B R (runs j).1 c ∧
            ((unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            Iso A B R (runs j).1 c (runs j).2)).card)
    have hterm : ∀ c ∈ T, unifProb (acceptedRuns A B R δ J K L)
        (fun runs => J ≤ (Finset.univ.filter fun j : Fin J =>
          ¬ (CleanFor B R (runs j).1 c ∧
            ((unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            Iso A B R (runs j).1 c (runs j).2)).card) ≤ (n : ℝ) ^ (-D) := by
      intro c hc
      set q := unifProb S (fun x => ¬ (CleanFor B R x.1 c ∧
        ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
        Iso A B R x.1 c x.2)) with hqdef
      have hq0 : 0 ≤ q := unifProb_nonneg _ _
      have hbt := binom_tail S (fun x => ¬ (CleanFor B R x.1 c ∧
        ((unmarkedClass A B R x.1 (residue x.1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
        Iso A B R x.1 c x.2)) J J
      have hacc : acceptedRuns A B R δ J K L = Fintype.piFinset fun _ : Fin J => S := rfl
      rw [hacc]
      refine le_trans (le_of_eq ?_) (le_trans hbt ?_)
      · unfold unifProb; congr; funext x; congr 2; ext j; simp only [Finset.mem_filter]
      rw [Nat.choose_self, Nat.cast_one, one_mul]
      exact pow_le_rpow q D J n hq0 (hq c hc) (by positivity) hnpos1 (by linarith)
    have hsum : ∑ c ∈ T, unifProb (acceptedRuns A B R δ J K L)
        (fun runs => J ≤ (Finset.univ.filter fun j : Fin J =>
          ¬ (CleanFor B R (runs j).1 c ∧
            ((unmarkedClass A B R (runs j).1 (residue (runs j).1 c)).card : ℝ) ≤ 2 * heavyThreshold n δ ∧
            Iso A B R (runs j).1 c (runs j).2)).card) ≤ (T.card : ℝ) * (n : ℝ) ^ (-D) := by
      have := Finset.sum_le_sum hterm
      simpa using this
    have hTcard : (T.card : ℝ) ≤ (n : ℝ) ^ ((κ : ℝ) + 1) := Tcard_le H κ n (by omega)
    have hnpos : (0:ℝ) < n := by exact_mod_cast hnpos1
    have hfinal : (T.card : ℝ) * (n : ℝ) ^ (-D) ≤ (n : ℝ) ^ (-d) := by
      calc (T.card : ℝ) * (n : ℝ) ^ (-D) ≤ (n : ℝ) ^ ((κ : ℝ) + 1) * (n : ℝ) ^ (-D) :=
            mul_le_mul_of_nonneg_right hTcard (by positivity)
        _ = (n : ℝ) ^ ((κ : ℝ) + 1 + -D) := by rw [← Real.rpow_add hnpos]
        _ ≤ (n : ℝ) ^ (-d) := by
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos1)
            rw [hD]; linarith
    calc _ ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ ≤ _ := hsum
      _ ≤ _ := hfinal

end CL

end RS3_U411

open RecoveryStorage3SUM.Adaptive in
open MeasureTheory in
open Classical in
theorem solution
(H κ : ℕ) (δ : ℝ) (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (d : ℝ) (hd : 0 < d) :
    ∃ cK₀ : ℕ, ∀ cK cJ : ℕ, cK₀ ≤ cK → 1 ≤ cJ → ∃ n₀ : ℕ, ∀ A B R : Finset ℤ,
      n₀ ≤ A.card → B.card = A.card →
      (∀ a ∈ A, PolyBounded H κ A.card a) → (∀ b ∈ B, PolyBounded H κ A.card b) →
      R ∈ sampleSpace A δ → HeavyCovered A B R δ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (build : Fin (logCount cJ A.card) × (Fin (logCount cK A.card) × Fin (numParts A.card δ)) →
          ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ)
        (η : ℝ), 0 ≤ η → InverterLaw μ build η →
        unifAvg (acceptedRuns A B R δ (logCount cJ A.card) (logCount cK A.card) (numParts A.card δ))
            (fun runs => μ.real {ω | ¬ ∀ c : ℤ, PolyBounded H κ A.card c →
              ∃ j, CleanFor B R (runs j).1 c ∧
                recoverOutput B R (toRun (runs j))
                    (runInverters B R (fun kl => build (j, kl)) (toRun (runs j)) ω)
                    (numParts A.card δ) (residue (runs j).1 c) =
                  unmarkedClass A B R (runs j).1 (residue (runs j).1 c)}) ≤
          (A.card : ℝ) ^ (-d) +
            (logCount cJ A.card : ℝ) * (logCount cK A.card : ℝ) * (numParts A.card δ : ℝ) * η := by
  exact RS3_U411.main H κ δ hδ₀ hδ₁ d hd
