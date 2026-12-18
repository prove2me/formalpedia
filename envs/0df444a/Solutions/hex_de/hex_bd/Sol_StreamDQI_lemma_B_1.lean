-- Prove2me | solution 1 for StreamDQI.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:49.359176+00:00
-- url     : https://prove2.me/submissions/6a06bc18-9125-4ff8-8ece-8b3cbff90a9b

import Mathlib
import Definitions.hex_80.hex_88.Def_StreamDQI_Hermite

set_option autoImplicit false

open StreamDQI Polynomial

namespace B1Aux

variable {q : ℕ} [Fact q.Prime]

lemma polyOf_coeff {K : ℕ} (u : Fin K → ZMod q) (r : ℕ) :
    (polyOf u).coeff r = if h : r < K then u ⟨r, h⟩ else 0 := by
  unfold polyOf
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      ext
      exact h'.symm
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro h'
    exact h (h' ▸ b.2)

lemma polyOf_zero {K : ℕ} : polyOf (0 : Fin K → ZMod q) = 0 := by
  ext r
  rw [polyOf_coeff]
  split_ifs <;> simp

lemma polyOf_injective {K : ℕ} : Function.Injective (polyOf (q := q) (K := K)) := by
  intro u v h
  funext r
  have := congrArg (fun p => p.coeff r) h
  simpa [polyOf_coeff, r.2] using this

lemma polyOf_sub {K : ℕ} (u v : Fin K → ZMod q) : polyOf (u - v) = polyOf u - polyOf v := by
  ext r
  simp only [coeff_sub, polyOf_coeff]
  split_ifs <;> simp

lemma codeword_sub {n K ℓ : ℕ} (a : Fin n → ZMod q) (u v : Fin K → ZMod q) (i : Fin n) :
    codeword (ℓ := ℓ) a (u - v) i = codeword (ℓ := ℓ) a u i - codeword (ℓ := ℓ) a v i := by
  unfold codeword jet
  funext j
  simp [polyOf_sub, map_sub]

lemma jet_zero_dvd {ℓ : ℕ} (f : (ZMod q)[X]) (a : ZMod q) (h : jet ℓ f a = 0) :
    (X - C a) ^ ℓ ∣ f := by
  have hX : X ^ ℓ ∣ taylor a f := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [taylor_coeff]
    have := congrFun h ⟨d, hd⟩
    simpa [jet] using this
  obtain ⟨g, hg⟩ := hX
  have hf : f = (taylor a f).comp (X - C a) := by
    rw [taylor_apply, comp_assoc]
    simp
  rw [hf, hg, mul_comp, X_pow_comp]
  exact dvd_mul_right _ _

lemma evalPt_injective : Function.Injective (evalPt q) := by
  intro i j h
  unfold evalPt at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  have hq := (Fact.out : q.Prime).two_le
  have hi : i.val + 1 < q := by have := i.2; omega
  have hj : j.val + 1 < q := by have := j.2; omega
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  exact Fin.ext (by omega)

/-- Nonzero messages whose codewords vanish on `A` are few. -/
lemma kernel_card (ℓ K : ℕ) (A : Finset (Fin (q - 1))) :
    ((Finset.univ.filter (fun g : Fin K → ZMod q =>
        g ≠ 0 ∧ ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) g i = 0)).card : ℝ) *
      (q : ℝ) ^ (ℓ * A.card) ≤ (q : ℝ) ^ K := by
  classical
  set P : (ZMod q)[X] := ∏ i ∈ A, (X - C (evalPt q i)) ^ ℓ with hP
  have hPmonic : P.Monic := monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow ℓ
  have hPdeg : P.natDegree = ℓ * A.card := by
    rw [hP, natDegree_prod_of_monic _ _ fun i _ => (monic_X_sub_C _).pow ℓ]
    simp [natDegree_pow, natDegree_X_sub_C, mul_comm]
  have hcop : (A : Set (Fin (q - 1))).Pairwise
      (Function.onFun IsCoprime fun i => (X - C (evalPt q i)) ^ ℓ) := by
    intro i _ j _ hij
    exact ((pairwise_coprime_X_sub_C evalPt_injective) hij).pow
  set G := Finset.univ.filter (fun g : Fin K → ZMod q =>
        g ≠ 0 ∧ ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) g i = 0) with hG
  have hdvd : ∀ g ∈ G, P ∣ polyOf g := by
    intro g hg
    rw [hG, Finset.mem_filter] at hg
    exact Finset.prod_dvd_of_coprime hcop fun i hi => jet_zero_dvd _ _ (hg.2.2 i hi)
  have hne : ∀ g ∈ G, polyOf g ≠ 0 := by
    intro g hg h0
    rw [hG, Finset.mem_filter] at hg
    exact hg.2.1 (polyOf_injective (h0.trans polyOf_zero.symm))
  have hdeg : ∀ g : Fin K → ZMod q, ∀ r, K ≤ r → (polyOf g).coeff r = 0 := by
    intro g r hr
    rw [polyOf_coeff, dif_neg (by omega)]
  have hnat : ∀ g ∈ G, (polyOf g).natDegree < K := by
    intro g hg
    have h0 := hne g hg
    rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro m hm
    exact hdeg g m hm
  by_cases hK : K ≤ ℓ * A.card
  · have hempty : G = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      have h1 := natDegree_le_of_dvd (hdvd g hg) (hne g hg)
      have h2 := hnat g hg
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  · push_neg at hK
    set m := K - ℓ * A.card with hm
    have hinj : Set.InjOn (fun g : Fin K → ZMod q => fun r : Fin m => (polyOf g /ₘ P).coeff r)
        (G : Set (Fin K → ZMod q)) := by
      intro g₁ hg₁ g₂ hg₂ heq
      have hdivdeg : ∀ g ∈ G, ∀ r, m ≤ r → (polyOf g /ₘ P).coeff r = 0 := by
        intro g hg r hr
        apply coeff_eq_zero_of_natDegree_lt
        rw [natDegree_divByMonic _ hPmonic, hPdeg]
        have := hnat g hg
        omega
      have hq : polyOf g₁ /ₘ P = polyOf g₂ /ₘ P := by
        ext r
        by_cases hr : r < m
        · exact congrFun heq ⟨r, hr⟩
        · rw [hdivdeg g₁ hg₁ r (by omega), hdivdeg g₂ hg₂ r (by omega)]
      have e1 : polyOf g₁ = P * (polyOf g₁ /ₘ P) := by
        have := modByMonic_add_div (polyOf g₁) P
        rw [(modByMonic_eq_zero_iff_dvd hPmonic).mpr (hdvd g₁ hg₁), zero_add] at this
        exact this.symm
      have e2 : polyOf g₂ = P * (polyOf g₂ /ₘ P) := by
        have := modByMonic_add_div (polyOf g₂) P
        rw [(modByMonic_eq_zero_iff_dvd hPmonic).mpr (hdvd g₂ hg₂), zero_add] at this
        exact this.symm
      exact polyOf_injective (by rw [e1, e2, hq])
    have hcard : G.card ≤ q ^ m := by
      have := Finset.card_le_card_of_injOn _ (fun g _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_fun, ZMod.card] using this
    have hcardR : (G.card : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast hcard
    calc (G.card : ℝ) * (q : ℝ) ^ (ℓ * A.card) ≤ (q : ℝ) ^ m * (q : ℝ) ^ (ℓ * A.card) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (q : ℝ) ^ K := by rw [← pow_add, hm, Nat.sub_add_cancel hK.le]

end B1Aux

namespace B1Aux

lemma card_contain {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (hk : 1 ≤ k) (x : α) :
    ((Finset.powersetCard k (Finset.univ : Finset α)).filter (fun T => x ∈ T)).card =
      (Fintype.card α - 1).choose (k - 1) := by
  have himg : (Finset.powersetCard k Finset.univ).filter (fun T => x ∈ T) =
      (Finset.powersetCard (k - 1) (Finset.univ.erase x)).image (insert x) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hT⟩, hx⟩
      refine ⟨T.erase x, ⟨?_, ?_⟩, Finset.insert_erase hx⟩
      · intro y hy
        rw [Finset.mem_erase] at hy ⊢
        exact ⟨hy.1, Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem hx, hT]
    · rintro ⟨T', ⟨hT'sub, hT'card⟩, rfl⟩
      have hxT' : x ∉ T' := fun h => by
        have := hT'sub h
        simp at this
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hxT', hT'card]
      omega
  rw [himg, Finset.card_image_of_injOn, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  intro A hA B hB hAB
  have hxA : x ∉ A := fun h => by
    have := (Finset.mem_powersetCard.mp hA).1 h
    simp at this
  have hxB : x ∉ B := fun h => by
    have := (Finset.mem_powersetCard.mp hB).1 h
    simp at this
  have h := congrArg (fun T => Finset.erase T x) hAB
  simp only [Finset.erase_insert hxA, Finset.erase_insert hxB] at h
  exact h

lemma card_contain2 {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (x y : α) (hxy : x ≠ y) :
    ((Finset.powersetCard k (Finset.univ : Finset α)).filter (fun T => x ∈ T ∧ y ∈ T)).card *
        (Fintype.card α * (Fintype.card α - 1)) ≤
      (Fintype.card α).choose k * (k * (k - 1)) := by
  by_cases hk : 2 ≤ k
  · have hN : 2 ≤ Fintype.card α := by
      have := Finset.card_le_univ ({x, y} : Finset α)
      rw [Finset.card_pair hxy] at this
      exact this
    have hsub : (Finset.powersetCard k Finset.univ).filter (fun T => x ∈ T ∧ y ∈ T) ⊆
        (Finset.powersetCard (k - 2) ((Finset.univ.erase x).erase y)).image
          (fun T => insert x (insert y T)) := by
      intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      rw [Finset.mem_image]
      refine ⟨(T.erase x).erase y, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro z hz
          rw [Finset.mem_erase, Finset.mem_erase] at hz ⊢
          exact ⟨hz.1, hz.2.1, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hT.2.2⟩),
            Finset.card_erase_of_mem hT.2.1, hT.1.2]
          omega
      · rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hxy.symm, hT.2.2⟩), Finset.insert_erase hT.2.1]
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm,
      Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hc
    set N := Fintype.card α with hNdef
    have e1 : N * (N - 1).choose (k - 1) = N.choose k * k := by
      have := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    have e2 : (N - 1) * (N - 2).choose (k - 2) = (N - 1).choose (k - 1) * (k - 1) := by
      have := Nat.add_one_mul_choose_eq (N - 2) (k - 2)
      rwa [show N - 2 + 1 = N - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    calc ((Finset.powersetCard k Finset.univ).filter (fun T => x ∈ T ∧ y ∈ T)).card * (N * (N - 1))
        ≤ (N - 2).choose (k - 2) * (N * (N - 1)) := Nat.mul_le_mul_right _ hc
      _ = N * ((N - 1) * (N - 2).choose (k - 2)) := by ring
      _ = N * ((N - 1).choose (k - 1) * (k - 1)) := by rw [e2]
      _ = (N * (N - 1).choose (k - 1)) * (k - 1) := by ring
      _ = N.choose k * (k * (k - 1)) := by rw [e1]; ring
  · have hempty : (Finset.powersetCard k (Finset.univ : Finset α)).filter
        (fun T => x ∈ T ∧ y ∈ T) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
      have : ({x, y} : Finset α) ⊆ T := by
        intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hT.2.1
        · exact hT.2.2
      have := Finset.card_le_card this
      rw [Finset.card_pair hxy] at this
      omega
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

end B1Aux

namespace B1Aux

variable {q ℓ : ℕ} [Fact q.Prime]

lemma codeword_zero {n K : ℕ} (a : Fin n → ZMod q) (i : Fin n) :
    codeword (ℓ := ℓ) a (0 : Fin K → ZMod q) i = 0 := by
  unfold codeword jet
  funext j
  simp [polyOf_zero]

lemma cnt_eq {K : ℕ} (u : Fin K → ZMod q) (A : Finset (Fin (q - 1))) :
    ((Finset.univ.filter (fun u' : Fin K → ZMod q =>
        ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i)).card : ℝ) =
      1 + ((Finset.univ.filter (fun g : Fin K → ZMod q =>
        g ≠ 0 ∧ ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) g i = 0)).card : ℝ) := by
  classical
  have h1 : (Finset.univ.filter (fun u' : Fin K → ZMod q =>
        ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i)).card =
      (Finset.univ.filter (fun g : Fin K → ZMod q =>
        ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) g i = 0)).card := by
    apply Finset.card_equiv (Equiv.subRight u)
    intro u'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply, codeword_sub,
      sub_eq_zero]
  have h2 : Finset.univ.filter (fun g : Fin K → ZMod q =>
        ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) g i = 0) =
      insert 0 (Finset.univ.filter (fun g : Fin K → ZMod q =>
        g ≠ 0 ∧ ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) g i = 0)) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      by_cases hg : g = 0
      · left; exact hg
      · right; exact ⟨hg, h⟩
    · rintro (rfl | ⟨_, h⟩)
      · intro i _; exact codeword_zero _ i
      · exact h
  rw [h1, h2, Finset.card_insert_of_notMem (by simp)]
  push_cast
  ring

/-- The pair sum for a fixed message `u`. -/
lemma pair_sum_bound (u : Fin (Kdim q ℓ) → ZMod q) (ρ ρ2 : ℝ) (h0 : 0 ≤ ρ2) (h1 : ρ2 ≤ ρ)
    (hid : ρ2 + (ρ - ρ2) / (q : ℝ) ^ ℓ = ρ ^ 2) :
    ∑ u' : Fin (Kdim q ℓ) → ZMod q, ∏ i : Fin (q - 1),
        (ρ2 + (if codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
          then ρ - ρ2 else 0)) ≤
      ρ ^ (q - 1) + (q : ℝ) ^ Kdim q ℓ * (ρ ^ 2) ^ (q - 1) := by
  classical
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  set n := q - 1 with hn
  have hexp : ∀ u' : Fin (Kdim q ℓ) → ZMod q, ∏ i : Fin (q - 1),
      (ρ2 + (if codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
        then ρ - ρ2 else 0)) =
      ∑ A ∈ (Finset.univ : Finset (Fin (q - 1))).powerset,
        (if ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
          then (ρ - ρ2) ^ A.card else 0) * ρ2 ^ (n - A.card) := by
    intro u'
    rw [show (∏ i : Fin (q - 1), (ρ2 + (if codeword (ℓ := ℓ) (evalPt q) u' i =
        codeword (ℓ := ℓ) (evalPt q) u i then ρ - ρ2 else 0))) =
        ∏ i : Fin (q - 1), ((if codeword (ℓ := ℓ) (evalPt q) u' i =
          codeword (ℓ := ℓ) (evalPt q) u i then ρ - ρ2 else 0) + ρ2) from
        Finset.prod_congr rfl fun i _ => add_comm _ _, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_ite_zero, Finset.prod_const, Finset.prod_const, Finset.card_sdiff,
      Finset.card_univ, Fintype.card_fin]
    simp [hn]
  simp only [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ A ∈ (Finset.univ : Finset (Fin (q - 1))).powerset,
      ∑ u' : Fin (Kdim q ℓ) → ZMod q,
        (if ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
          then (ρ - ρ2) ^ A.card else 0) * ρ2 ^ (n - A.card) ≤
      (ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card) +
        (q : ℝ) ^ Kdim q ℓ * (((ρ - ρ2) / (q : ℝ) ^ ℓ) ^ A.card * ρ2 ^ (n - A.card)) := by
    intro A _
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt_eq u A]
    have hk := kernel_card (q := q) ℓ (Kdim q ℓ) A
    set Z := ((Finset.univ.filter (fun g : Fin (Kdim q ℓ) → ZMod q =>
        g ≠ 0 ∧ ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) g i = 0)).card : ℝ) with hZ
    have hw : 0 ≤ (ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card) := by
      apply mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _)
    have hqA : (0 : ℝ) < (q : ℝ) ^ (ℓ * A.card) := by positivity
    have hZle : Z ≤ (q : ℝ) ^ Kdim q ℓ / (q : ℝ) ^ (ℓ * A.card) := by
      rw [le_div_iff₀ hqA]; exact hk
    calc (1 + Z) * ((ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card))
        = (ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card) + Z * ((ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card)) := by
          ring
      _ ≤ (ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card) +
          (q : ℝ) ^ Kdim q ℓ / (q : ℝ) ^ (ℓ * A.card) * ((ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card)) := by
          gcongr
      _ = (ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card) +
          (q : ℝ) ^ Kdim q ℓ * (((ρ - ρ2) / (q : ℝ) ^ ℓ) ^ A.card * ρ2 ^ (n - A.card)) := by
          rw [div_pow, ← pow_mul]
          field_simp
  calc ∑ A ∈ (Finset.univ : Finset (Fin (q - 1))).powerset, ∑ u' : Fin (Kdim q ℓ) → ZMod q,
        (if ∀ i ∈ A, codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
          then (ρ - ρ2) ^ A.card else 0) * ρ2 ^ (n - A.card)
      ≤ ∑ A ∈ (Finset.univ : Finset (Fin (q - 1))).powerset,
          ((ρ - ρ2) ^ A.card * ρ2 ^ (n - A.card) +
            (q : ℝ) ^ Kdim q ℓ * (((ρ - ρ2) / (q : ℝ) ^ ℓ) ^ A.card * ρ2 ^ (n - A.card))) :=
        Finset.sum_le_sum hinner
    _ = ((ρ - ρ2) + ρ2) ^ n + (q : ℝ) ^ Kdim q ℓ * (((ρ - ρ2) / (q : ℝ) ^ ℓ) + ρ2) ^ n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have e1 := Finset.sum_pow_mul_eq_add_pow (ρ - ρ2) ρ2 (Finset.univ : Finset (Fin (q - 1)))
        have e2 := Finset.sum_pow_mul_eq_add_pow ((ρ - ρ2) / (q : ℝ) ^ ℓ) ρ2
          (Finset.univ : Finset (Fin (q - 1)))
        rw [Finset.card_univ, Fintype.card_fin] at e1 e2
        rw [e1, e2]
    _ = ρ ^ n + (q : ℝ) ^ Kdim q ℓ * (ρ ^ 2) ^ n := by
        rw [sub_add_cancel, ← hid, add_comm ((ρ - ρ2) / (q : ℝ) ^ ℓ)]

end B1Aux

namespace B1Aux

variable {q ℓ : ℕ} [Fact q.Prime]

/-- Satisfaction indicator of a message. -/
noncomputable def satI (S : Fin (q - 1) → Finset (Sym q ℓ)) (u : Fin (Kdim q ℓ) → ZMod q) : ℝ := by
  classical
  exact if ∀ i, codeword (ℓ := ℓ) (evalPt q) u i ∈ S i then 1 else 0

lemma card_symF : Fintype.card (Sym q ℓ) = q ^ ℓ := by
  simp [StreamDQI.Sym, Fintype.card_fun, ZMod.card]

lemma instances_eq : instances q ℓ = Fintype.piFinset (fun _ : Fin (q - 1) =>
    Finset.powersetCard ((q ^ ℓ - 1) / 2) (Finset.univ : Finset (Sym q ℓ))) := by
  classical
  unfold instances
  ext S
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ, IsInstance]

lemma satI_eq (S : Fin (q - 1) → Finset (Sym q ℓ)) (u : Fin (Kdim q ℓ) → ZMod q) :
    satI S u = ∏ i, (if codeword (ℓ := ℓ) (evalPt q) u i ∈ S i then (1 : ℝ) else 0) := by
  classical
  unfold satI
  rw [Fintype.prod_boole]
  congr

lemma satI_nonneg (S : Fin (q - 1) → Finset (Sym q ℓ)) (u : Fin (Kdim q ℓ) → ZMod q) :
    0 ≤ satI S u := by
  unfold satI; split_ifs <;> norm_num

lemma card_instances : ((instances q ℓ).card : ℝ) =
    (((q ^ ℓ).choose ((q ^ ℓ - 1) / 2) : ℕ) : ℝ) ^ (q - 1) := by
  rw [instances_eq, Fintype.card_piFinset, Finset.prod_const, Finset.card_powersetCard,
    Finset.card_univ, card_symF, Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

lemma sum_satI (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (u : Fin (Kdim q ℓ) → ZMod q) :
    ∑ S ∈ instances q ℓ, satI S u =
      (((q ^ ℓ - 1).choose ((q ^ ℓ - 1) / 2 - 1) : ℕ) : ℝ) ^ (q - 1) := by
  classical
  have hN : 3 ≤ q ^ ℓ := le_trans hq (Nat.le_self_pow (by omega) q)
  have hk : 1 ≤ (q ^ ℓ - 1) / 2 := by omega
  simp only [satI_eq]
  rw [instances_eq, Finset.sum_prod_piFinset (Finset.powersetCard ((q ^ ℓ - 1) / 2)
    (Finset.univ : Finset (Sym q ℓ))) (fun i T => if codeword (ℓ := ℓ) (evalPt q) u i ∈ T
      then (1 : ℝ) else 0)]
  rw [← Fin.prod_const (q - 1) ((((q ^ ℓ - 1).choose ((q ^ ℓ - 1) / 2 - 1) : ℕ) : ℝ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.sum_boole, card_contain _ hk, card_symF]

lemma sum_satI2 (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) (u u' : Fin (Kdim q ℓ) → ZMod q) :
    ∑ S ∈ instances q ℓ, satI S u * satI S u' ≤
      (((q ^ ℓ).choose ((q ^ ℓ - 1) / 2) : ℕ) : ℝ) ^ (q - 1) *
        ∏ i : Fin (q - 1), (((((q ^ ℓ - 1) / 2 : ℕ) : ℝ) * ((((q ^ ℓ - 1) / 2 : ℕ) : ℝ) - 1) /
            (((q ^ ℓ : ℕ) : ℝ) * (((q ^ ℓ : ℕ) : ℝ) - 1))) +
          (if codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
            then (((q ^ ℓ - 1) / 2 : ℕ) : ℝ) / ((q ^ ℓ : ℕ) : ℝ) -
              ((((q ^ ℓ - 1) / 2 : ℕ) : ℝ) * ((((q ^ ℓ - 1) / 2 : ℕ) : ℝ) - 1) /
                (((q ^ ℓ : ℕ) : ℝ) * (((q ^ ℓ : ℕ) : ℝ) - 1))) else 0)) := by
  classical
  set N := q ^ ℓ with hNdef
  set k := (q ^ ℓ - 1) / 2 with hkdef
  have hN : 3 ≤ N := le_trans hq (Nat.le_self_pow (by omega) q)
  have hk : 1 ≤ k := by omega
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set M := ((N.choose k : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by
    rw [hM]; exact_mod_cast Nat.choose_pos (by omega)
  simp only [satI_eq, ← Finset.prod_mul_distrib]
  rw [instances_eq, Finset.sum_prod_piFinset (Finset.powersetCard k
    (Finset.univ : Finset (Sym q ℓ))) (fun i T => (if codeword (ℓ := ℓ) (evalPt q) u i ∈ T
      then (1 : ℝ) else 0) * (if codeword (ℓ := ℓ) (evalPt q) u' i ∈ T then (1 : ℝ) else 0)),
    ← Fin.prod_const (q - 1) M, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    apply Finset.sum_nonneg
    intro T _
    split_ifs <;> norm_num
  · intro i _
    set x := codeword (ℓ := ℓ) (evalPt q) u i
    set y := codeword (ℓ := ℓ) (evalPt q) u' i
    have hsum : ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Sym q ℓ)),
        (if x ∈ T then (1 : ℝ) else 0) * (if y ∈ T then (1 : ℝ) else 0) =
        (((Finset.powersetCard k (Finset.univ : Finset (Sym q ℓ))).filter
          (fun T => x ∈ T ∧ y ∈ T)).card : ℝ) := by
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun T _ => ?_
      split_ifs <;> simp_all
    rw [hsum]
    by_cases hxy : y = x
    · rw [if_pos hxy, hxy]
      have hfx : (Finset.powersetCard k (Finset.univ : Finset (Sym q ℓ))).filter
          (fun T => x ∈ T ∧ x ∈ T) =
          (Finset.powersetCard k (Finset.univ : Finset (Sym q ℓ))).filter (fun T => x ∈ T) := by
        simp
      rw [hfx, card_contain _ hk, card_symF]
      have e1 := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hk] at e1
      have e1R : (N : ℝ) * (((N - 1).choose (k - 1) : ℕ) : ℝ) = M * k := by
        rw [hM]; exact_mod_cast e1
      have hNpos : (0 : ℝ) < N := by linarith
      rw [show M * ((k : ℝ) * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) +
          ((k : ℝ) / (N : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)))) =
          M * k / N by ring]
      rw [le_div_iff₀ hNpos, mul_comm]
      exact e1R.le
    · rw [if_neg hxy, add_zero]
      have h2 := card_contain2 k x y (Ne.symm hxy)
      rw [card_symF] at h2
      have h2R : (((Finset.powersetCard k (Finset.univ : Finset (Sym q ℓ))).filter
          (fun T => x ∈ T ∧ y ∈ T)).card : ℝ) * ((N : ℝ) * ((N : ℝ) - 1)) ≤ M * (k * ((k : ℝ) - 1)) := by
        have := h2
        have h' : ((((Finset.powersetCard k (Finset.univ : Finset (Sym q ℓ))).filter
            (fun T => x ∈ T ∧ y ∈ T)).card * (N * (N - 1)) : ℕ) : ℝ) ≤
            ((N.choose k * (k * (k - 1)) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast [show 1 ≤ N by omega, hk] at h'
        rw [hM]; linarith
      have hden : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
      rw [show M * ((k : ℝ) * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) =
        M * ((k : ℝ) * ((k : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) by ring, le_div_iff₀ hden]
      exact h2R

end B1Aux

namespace B1Aux

variable {q ℓ : ℕ} [Fact q.Prime]

lemma satI_eq_zero_iff (S : Fin (q - 1) → Finset (Sym q ℓ)) (u : Fin (Kdim q ℓ) → ZMod q) :
    satI S u = 0 ↔ ¬ ∀ i, codeword (ℓ := ℓ) (evalPt q) u i ∈ S i := by
  unfold satI
  split_ifs with h <;> simp [h]

lemma score_lt_iff (hq : 3 ≤ q) (S : Fin (q - 1) → Finset (Sym q ℓ)) (u : Fin (Kdim q ℓ) → ZMod q) :
    score S u < q - 1 ↔ ¬ ∀ i, codeword (ℓ := ℓ) (evalPt q) u i ∈ S i := by
  classical
  unfold score
  constructor
  · intro h hall
    have : (Finset.univ.filter fun i => codeword (ℓ := ℓ) (evalPt q) u i ∈ S i) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => hall i
    rw [this, Finset.card_univ, Fintype.card_fin] at h
    exact lt_irrefl _ h
  · intro h
    push_neg at h
    obtain ⟨i, hi⟩ := h
    have hss : (Finset.univ.filter fun i => codeword (ℓ := ℓ) (evalPt q) u i ∈ S i) ⊂ Finset.univ :=
      Finset.filter_ssubset.mpr ⟨i, Finset.mem_univ _, hi⟩
    have := Finset.card_lt_card hss
    rwa [Finset.card_univ, Fintype.card_fin] at this

lemma opt_iff (hq : 3 ≤ q) (S : Fin (q - 1) → Finset (Sym q ℓ)) :
    OPT S < q - 1 ↔ ∑ u, satI S u = 0 := by
  classical
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _ => satI_nonneg S u)]
  unfold OPT
  rw [Finset.sup_lt_iff (by simp only [bot_eq_zero']; omega)]
  constructor
  · intro h u hu
    exact (satI_eq_zero_iff S u).mpr ((score_lt_iff hq S u).mp (h u hu))
  · intro h u hu
    exact (score_lt_iff hq S u).mpr ((satI_eq_zero_iff S u).mp (h u hu))

lemma k_real (hq : 3 ≤ q) : ((((q ^ ℓ - 1) / 2 : ℕ)) : ℝ) = ((q : ℝ) ^ ℓ - 1) / 2 := by
  have hodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd.pow (n := ℓ)
  have : (q ^ ℓ - 1) / 2 = k := by omega
  rw [this]
  have h2 : ((q ^ ℓ : ℕ) : ℝ) = 2 * k + 1 := by exact_mod_cast hk
  push_cast at h2
  linarith

/-- The second-moment bound. -/
lemma part1 (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) :
    muProb q ℓ (fun S => OPT S < q - 1) ≤ (((q : ℝ) ^ Kdim q ℓ) * rhoL q ℓ ^ (q - 1))⁻¹ := by
  classical
  set N := q ^ ℓ with hNdef
  set k := (q ^ ℓ - 1) / 2 with hkdef
  have hN : 3 ≤ N := le_trans hq (Nat.le_self_pow (by omega) q)
  have hk : 1 ≤ k := by omega
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNq : ((N : ℕ) : ℝ) = (q : ℝ) ^ ℓ := by rw [hNdef]; push_cast; ring
  have hkR : (k : ℝ) = ((q : ℝ) ^ ℓ - 1) / 2 := k_real hq
  set M := ((N.choose k : ℕ) : ℝ) with hM
  have hMpos : 0 < M := by rw [hM]; exact_mod_cast Nat.choose_pos (by omega)
  set ρ : ℝ := (k : ℝ) / (N : ℝ) with hρ
  set ρ2 : ℝ := (k : ℝ) * ((k : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) with hρ2
  have hρrho : ρ = rhoL q ℓ := by
    rw [hρ, hkR, hNq]; unfold rhoL; field_simp
  have hρpos : 0 < ρ := by rw [hρ]; apply div_pos (by exact_mod_cast hk) (by linarith)
  have hkle : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ ρ2 := by
    rw [hρ2]; apply div_nonneg (by nlinarith) (by nlinarith)
  have h1 : ρ2 ≤ ρ := by
    rw [hρ2, hρ, div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ k) (by linarith : (0:ℝ) ≤ N))
      (by linarith : (0:ℝ) ≤ N - k)]
  have hid : ρ2 + (ρ - ρ2) / (q : ℝ) ^ ℓ = ρ ^ 2 := by
    rw [← hNq, hρ2, hρ]
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hC1 : (((N - 1).choose (k - 1) : ℕ) : ℝ) = M * ρ := by
    have e1 := Nat.add_one_mul_choose_eq (N - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hk] at e1
    have e1R : (N : ℝ) * (((N - 1).choose (k - 1) : ℕ) : ℝ) = M * k := by
      rw [hM]; exact_mod_cast e1
    rw [hρ]
    field_simp
    linarith
  set n := q - 1 with hn
  set Kq := (q : ℝ) ^ Kdim q ℓ with hKq
  set μ := Kq * ρ ^ n with hμ
  have hμpos : 0 < μ := by
    rw [hμ, hKq]
    have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    positivity
  set X : (Fin (q - 1) → Finset (Sym q ℓ)) → ℝ := fun S => ∑ u, satI S u with hX
  have hcardU : ((Finset.univ : Finset (Fin (Kdim q ℓ) → ZMod q)).card : ℝ) = Kq := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, hKq]
    push_cast; ring
  have hX1 : ∑ S ∈ instances q ℓ, X S = M ^ n * μ := by
    simp only [hX]
    rw [Finset.sum_comm]
    simp only [sum_satI hq hℓ]
    rw [Finset.sum_const, nsmul_eq_mul, hcardU]
    rw [show (((q ^ ℓ - 1).choose ((q ^ ℓ - 1) / 2 - 1) : ℕ) : ℝ) = M * ρ from hC1, hμ, mul_pow]
    ring
  have hX2 : ∑ S ∈ instances q ℓ, X S ^ 2 ≤ M ^ n * (μ + μ ^ 2) := by
    have hsq : ∀ S, X S ^ 2 = ∑ u, ∑ u', satI S u * satI S u' := by
      intro S
      simp only [hX]
      rw [sq, Finset.sum_mul_sum]
    simp only [hsq]
    rw [Finset.sum_comm]
    have step : ∀ u : Fin (Kdim q ℓ) → ZMod q,
        ∑ S ∈ instances q ℓ, ∑ u', satI S u * satI S u' ≤
          M ^ n * (ρ ^ n + Kq * (ρ ^ 2) ^ n) := by
      intro u
      rw [Finset.sum_comm]
      calc ∑ u', ∑ S ∈ instances q ℓ, satI S u * satI S u'
          ≤ ∑ u' : Fin (Kdim q ℓ) → ZMod q, M ^ n * ∏ i : Fin (q - 1), (ρ2 +
              (if codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
                then ρ - ρ2 else 0)) := by
            refine Finset.sum_le_sum fun u' _ => ?_
            exact sum_satI2 hq hℓ u u'
        _ = M ^ n * ∑ u' : Fin (Kdim q ℓ) → ZMod q, ∏ i : Fin (q - 1), (ρ2 +
              (if codeword (ℓ := ℓ) (evalPt q) u' i = codeword (ℓ := ℓ) (evalPt q) u i
                then ρ - ρ2 else 0)) := by rw [Finset.mul_sum]
        _ ≤ M ^ n * (ρ ^ n + Kq * (ρ ^ 2) ^ n) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pair_sum_bound u ρ ρ2 h0 h1 hid
    calc ∑ u, ∑ S ∈ instances q ℓ, ∑ u', satI S u * satI S u'
        ≤ ∑ _u : Fin (Kdim q ℓ) → ZMod q, M ^ n * (ρ ^ n + Kq * (ρ ^ 2) ^ n) :=
          Finset.sum_le_sum fun u _ => step u
      _ = M ^ n * (μ + μ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardU, hμ]
          ring
  -- Chebyshev
  have hcardI : ((instances q ℓ).card : ℝ) = M ^ n := by
    rw [card_instances]
  set Z := ((instances q ℓ).filter (fun S => X S = 0)).card with hZ
  have hcheb : (Z : ℝ) * μ ^ 2 ≤ M ^ n * μ := by
    have hA : (Z : ℝ) * μ ^ 2 ≤ ∑ S ∈ instances q ℓ, (X S - μ) ^ 2 := by
      calc (Z : ℝ) * μ ^ 2 = ∑ S ∈ (instances q ℓ).filter (fun S => X S = 0), (X S - μ) ^ 2 := by
            rw [Finset.sum_congr rfl (g := fun _ => μ ^ 2) (fun S hS => by
              rw [(Finset.mem_filter.mp hS).2]; ring), Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ instances q ℓ, (X S - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun S _ _ => sq_nonneg _)
    have hB : ∑ S ∈ instances q ℓ, (X S - μ) ^ 2 =
        ∑ S ∈ instances q ℓ, X S ^ 2 - 2 * μ * ∑ S ∈ instances q ℓ, X S +
          ((instances q ℓ).card : ℝ) * μ ^ 2 := by
      have : ∀ S, (X S - μ) ^ 2 = X S ^ 2 - 2 * μ * X S + μ ^ 2 := fun S => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    rw [hB, hX1, hcardI] at hA
    nlinarith [hX2]
  -- conclusion
  have key : (Z : ℝ) / ((instances q ℓ).card : ℝ) ≤ (Kq * rhoL q ℓ ^ (q - 1))⁻¹ := by
    rw [hcardI, ← hρrho]
    have hMn : 0 < M ^ n := by positivity
    rw [div_le_iff₀ hMn, ← hμ]
    rw [inv_mul_eq_div, le_div_iff₀ hμpos]
    nlinarith [hcheb]
  unfold muProb
  rw [Finset.filter_congr_decidable]
  convert key using 3
  rw [hZ]
  exact congrArg Finset.card (Finset.filter_congr fun S _ => opt_iff hq S)

end B1Aux

namespace B1Aux

variable {q ℓ : ℕ} [Fact q.Prime]

lemma part2 : ∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ (q ℓ : ℕ) [Fact q.Prime], q₀ ≤ q → 1 ≤ ℓ →
      (((q : ℝ) ^ Kdim q ℓ) * rhoL q ℓ ^ (q - 1))⁻¹ ≤
        Real.exp (-(c * ((q : ℝ) - 1) * (ℓ : ℝ) * Real.log q)) := by
  refine ⟨1 / 4, by norm_num, 81, fun q ℓ _ hq hℓ => ?_⟩
  have hq3 : 3 ≤ q := by omega
  have hqR : (81 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hqℓ : (q : ℝ) ≤ (q : ℝ) ^ ℓ := le_self_pow₀ (by linarith) (by omega)
  have hodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have hK : (Kdim q ℓ : ℝ) = (ℓ : ℝ) * ((q : ℝ) - 1) / 2 := by
    unfold Kdim
    obtain ⟨m, hm⟩ := hodd
    have : ℓ * (q - 1) / 2 = ℓ * m := by
      rw [hm, show 2 * m + 1 - 1 = 2 * m by omega, show ℓ * (2 * m) = 2 * (ℓ * m) by ring]
      omega
    rw [this]
    have hqm : (q : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    push_cast
    rw [hqm]; ring
  have hρ : (1 : ℝ) / 3 ≤ rhoL q ℓ := by
    unfold rhoL
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hρpos : 0 < rhoL q ℓ := by linarith
  have hpos : 0 < (q : ℝ) ^ Kdim q ℓ * rhoL q ℓ ^ (q - 1) := by positivity
  rw [← Real.exp_log hpos, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hK]
  have hn : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hn]
  have hlogρ : -Real.log 3 ≤ Real.log (rhoL q ℓ) := by
    have := Real.log_le_log (by norm_num) hρ
    rw [one_div, Real.log_inv] at this
    exact this
  have hlog81 : 4 * Real.log 3 ≤ Real.log q := by
    have : Real.log 81 = 4 * Real.log 3 := by
      rw [show (81 : ℝ) = 3 ^ 4 by norm_num, Real.log_pow]; norm_num
    rw [← this]
    exact Real.log_le_log (by norm_num) hqR
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hn0 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
  have h3 : ((q : ℝ) - 1) * Real.log 3 ≤ ((q : ℝ) - 1) * ((ℓ : ℝ) * Real.log q / 4) := by
    apply mul_le_mul_of_nonneg_left _ hn0
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hlogρ hn0]

end B1Aux

open B1Aux in
theorem solution :
    (∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
      muProb q ℓ (fun S => OPT S < q - 1) ≤
        (((q : ℝ) ^ Kdim q ℓ) * rhoL q ℓ ^ (q - 1))⁻¹) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ q₀ : ℕ, ∀ (q ℓ : ℕ) [Fact q.Prime], q₀ ≤ q → 1 ≤ ℓ →
      (((q : ℝ) ^ Kdim q ℓ) * rhoL q ℓ ^ (q - 1))⁻¹ ≤
        Real.exp (-(c * ((q : ℝ) - 1) * (ℓ : ℝ) * Real.log q))) :=
  ⟨fun q ℓ _ hq hℓ => part1 hq hℓ, part2⟩
