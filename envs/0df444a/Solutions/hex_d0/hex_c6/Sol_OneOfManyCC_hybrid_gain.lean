-- Prove2me | solution 1 for OneOfManyCC.hybrid_gain
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:58:45.2921+00:00
-- url     : https://prove2.me/submissions/1daab40e-102e-44b7-bddf-b1f55130117e

import Mathlib
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Definitions.hex_b2.hex_93.Def_OneOfManyCC_Hybrid
import Theorems.hex_16.hex_10.Thm_OneOfManyCC_lemma_5_1

section
namespace OneOfManyCC
namespace Dev.Hybrid

open Protocol

theorem aliceForces_of {A B O : Type} (P : Protocol A B O) (X : A) :
    ∀ L : Set (List Bool), (∀ w ∈ P.leaves, X ∈ P.aliceSet w → w ∈ L) → P.AliceForces L := by
  induction P with
  | leaf o =>
    intro L h
    exact h [] ⟨o, rfl⟩ (by simp [aliceSet])
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro L h
    cases hf : f X
    · left
      refine ih₀ _ (fun w hw hX => h (false :: w) hw ?_)
      simp only [aliceSet]
      exact ⟨hf, hX⟩
    · right
      refine ih₁ _ (fun w hw hX => h (true :: w) hw ?_)
      simp only [aliceSet]
      exact ⟨hf, hX⟩
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro L h
    exact ⟨ih₀ _ (fun w hw hX => h (false :: w) hw hX),
      ih₁ _ (fun w hw hX => h (true :: w) hw hX)⟩

theorem bobForces_of {A B O : Type} (P : Protocol A B O) (Y : B) :
    ∀ L : Set (List Bool), (∀ w ∈ P.leaves, Y ∈ P.bobSet w → w ∈ L) → P.BobForces L := by
  induction P with
  | leaf o =>
    intro L h
    exact h [] ⟨o, rfl⟩ (by simp [bobSet])
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro L h
    exact ⟨ih₀ _ (fun w hw hX => h (false :: w) hw hX),
      ih₁ _ (fun w hw hX => h (true :: w) hw hX)⟩
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro L h
    cases hf : g Y
    · left
      refine ih₀ _ (fun w hw hX => h (false :: w) hw ?_)
      simp only [bobSet]
      exact ⟨hf, hX⟩
    · right
      refine ih₁ _ (fun w hw hX => h (true :: w) hw ?_)
      simp only [bobSet]
      exact ⟨hf, hX⟩

variable {A B O : Type} {k : ℕ}

theorem hybrid_sub_leaves (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O)) (j : ℕ)
    (X : Fin k → A) (Y : Fin k → B) : P.hybridLeaves j X Y ⊆ P.leaves := by
  rintro w ⟨i, ⟨o, ho⟩, _⟩
  exact ⟨_, ho⟩

theorem alice_forces_of_inj (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (X : Fin k → A) (hX : Function.Injective X) (Y : Fin k → B) :
    P.AliceForces (P.hybridLeaves k X Y) := by
  refine aliceForces_of P ⟨X, hX⟩ _ ?_
  intro w hw hXw
  obtain ⟨⟨i, o⟩, ho⟩ := hw
  refine ⟨i, ⟨o, ho⟩, Or.inl ⟨i.isLt, ?_⟩⟩
  exact ⟨i, ⟨o, ho⟩, ⟨X, hX⟩, hXw, rfl⟩

theorem not_alice_forces_of_inj (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (X : Fin k → A) (Y : Fin k → B) (hY : Function.Injective Y) :
    ¬ P.AliceForces (P.hybridLeaves 0 X Y) := by
  have hx := lemma_5_1 P (P.hybridLeaves 0 X Y) (hybrid_sub_leaves P 0 X Y)
  have hb : P.BobForces (P.leaves \ P.hybridLeaves 0 X Y) := by
    refine bobForces_of P ⟨Y, hY⟩ _ ?_
    intro w hw hYw
    refine ⟨hw, ?_⟩
    rintro ⟨i, ⟨o, ho⟩, h | ⟨_, h⟩⟩
    · exact absurd h.1 (Nat.not_lt_zero _)
    · exact h ⟨i, ⟨o, ho⟩, ⟨Y, hY⟩, hYw, rfl⟩
  intro a
  rcases hx with ⟨_, h⟩ | ⟨_, h⟩
  · exact h hb
  · exact h a


/-! Probability part -/

theorem mass_left {S T : Type} [Fintype S] [Fintype T] (f : S → ℝ) (g : T → ℝ) (E : Set S) :
    mass (fun p : S × T => f p.1 * g p.2) {p | p.1 ∈ E} = (∑ s, E.indicator f s) * ∑ t, g t := by
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
  by_cases h : s ∈ E <;> simp [Set.indicator, h]

theorem mass_right {S T : Type} [Fintype S] [Fintype T] (f : S → ℝ) (g : T → ℝ) (E : Set T) :
    mass (fun p : S × T => f p.1 * g p.2) {p | p.2 ∈ E} = (∑ s, f s) * ∑ t, E.indicator g t := by
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
  by_cases h : t ∈ E <;> simp [Set.indicator, h]

theorem mass_mono {S : Type} [Fintype S] (f : S → ℝ) (hf : ∀ s, 0 ≤ f s) {E F : Set S}
    (h : E ⊆ F) : mass f E ≤ mass f F := by
  unfold mass
  exact Finset.sum_le_sum (fun s _ => Set.indicator_le_indicator_of_subset h hf s)

theorem sum_pow_eq_one {A : Type} [Fintype A] (k : ℕ) (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) :
    ∑ X : Fin k → A, ∏ l, μ (X l) = 1 := by
  have h := Finset.prod_univ_sum (fun (_ : Fin k) => (Finset.univ : Finset A)) (fun _ a => μ a)
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [hμ.2]


theorem fixed_a {A : Type} [Fintype A] [DecidableEq A] (k : ℕ) (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) (i j : Fin k) (hij : i ≠ j)
    (a : A) :
    ∑ X : Fin k → A, (∏ l, μ (X l)) * ((if X i = a then (1:ℝ) else 0) * (if X j = a then 1 else 0))
      = μ a * μ a := by
  have key : ∀ X : Fin k → A, (∏ l, μ (X l)) * ((if X i = a then (1:ℝ) else 0) * (if X j = a then 1 else 0))
      = ∏ l, (μ (X l) * (if l = i then (if X l = a then (1:ℝ) else 0) else 1) *
          (if l = j then (if X l = a then (1:ℝ) else 0) else 1)) := by
    intro X
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [Finset.prod_ite_eq' Finset.univ i (fun l => if X l = a then (1:ℝ) else 0)]
    rw [Finset.prod_ite_eq' Finset.univ j (fun l => if X l = a then (1:ℝ) else 0)]
    simp [mul_assoc]
  simp_rw [key]
  have h := Finset.prod_univ_sum (fun (_ : Fin k) => (Finset.univ : Finset A))
    (fun l b => μ b * (if l = i then (if b = a then (1:ℝ) else 0) else 1) *
          (if l = j then (if b = a then (1:ℝ) else 0) else 1))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  have : ∀ l : Fin k, ∑ b, μ b * (if l = i then (if b = a then (1:ℝ) else 0) else 1) *
          (if l = j then (if b = a then (1:ℝ) else 0) else 1)
        = (if l = i then μ a else 1) * (if l = j then μ a else 1) := by
    intro l
    by_cases h1 : l = i
    · have h2 : l ≠ j := fun h => hij (h1.symm.trans h)
      simp [h1, h2, hij]
    · by_cases h2 : l = j
      · simp [h1, h2, hij.symm]
      · simp [h1, h2, hμ.2]
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp


theorem pair_bound {A : Type} [Fintype A] (k : ℕ) (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) (c : ℝ)
    (hc : ∀ x, μ x ≤ c) (i j : Fin k) (hij : i ≠ j) :
    ∑ X : Fin k → A, {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X ≤ c := by
  classical
  have h1 : ∀ X : Fin k → A, {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X
      = ∑ a, (∏ l, μ (X l)) * ((if X i = a then (1:ℝ) else 0) * (if X j = a then 1 else 0)) := by
    intro X
    rw [← Finset.mul_sum]
    by_cases h : X i = X j
    · simp [Set.indicator, h]
    · have : ∀ a, (if X i = a then (1:ℝ) else 0) * (if X j = a then 1 else 0) = 0 := by
        intro a
        by_cases ha : X i = a
        · have : X j ≠ a := fun h' => h (ha.trans h'.symm)
          simp [this]
        · simp [ha]
      simp [Set.indicator, h, this]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [fixed_a k μ hμ i j hij]
  calc ∑ a, μ a * μ a ≤ ∑ a, c * μ a :=
        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (hc a) (hμ.1 a))
    _ = c := by rw [← Finset.mul_sum, hμ.2, mul_one]

theorem noninj_bound {A : Type} [Fintype A] (k : ℕ) (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) (c : ℝ)
    (hc : ∀ x, μ x ≤ c) :
    ∑ X : Fin k → A, {X : Fin k → A | ¬ Function.Injective X}.indicator (fun X => ∏ l, μ (X l)) X
      ≤ (∑ j : Fin k, (j.val : ℝ)) * c := by
  classical
  have hw : ∀ X : Fin k → A, 0 ≤ ∏ l, μ (X l) := fun X => Finset.prod_nonneg (fun l _ => hμ.1 _)
  have pt : ∀ X : Fin k → A, {X : Fin k → A | ¬ Function.Injective X}.indicator
      (fun X => ∏ l, μ (X l)) X ≤
      ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
        {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X := by
    intro X
    by_cases h : Function.Injective X
    · have : X ∉ {X : Fin k → A | ¬ Function.Injective X} := fun h' => h' h
      rw [Set.indicator_of_notMem this]
      exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ =>
        Set.indicator_nonneg (fun X _ => hw X) X))
    · have hmem : X ∈ {X : Fin k → A | ¬ Function.Injective X} := h
      rw [Set.indicator_of_mem hmem]
      simp only [Function.Injective, not_forall] at h
      obtain ⟨a, b, hab, hne⟩ := h
      have key : ∀ i j : Fin k, i < j → X i = X j →
          ∏ l, μ (X l) ≤ ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
            {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X := by
        intro i j hij hX
        have e : {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X
            = ∏ l, μ (X l) := Set.indicator_of_mem (show X ∈ {X : Fin k → A | X i = X j} from hX) _
        calc ∏ l, μ (X l)
            = {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X := e.symm
          _ ≤ ∑ i ∈ Finset.Iio j,
            {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X :=
              Finset.single_le_sum (f := fun i => {X : Fin k → A | X i = X j}.indicator
                (fun X => ∏ l, μ (X l)) X)
                (fun i _ => Set.indicator_nonneg (fun X _ => hw X) X) (Finset.mem_Iio.2 hij)
          _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.Iio j,
            {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X)
              (fun j _ => Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun X _ => hw X) X))
              (Finset.mem_univ j)
      rcases lt_or_gt_of_ne hne with h | h
      · exact key a b h hab
      · exact key b a h hab.symm
  calc _ ≤ ∑ X : Fin k → A, ∑ j : Fin k, ∑ i ∈ Finset.Iio j,
        {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X :=
        Finset.sum_le_sum (fun X _ => pt X)
    _ = ∑ j : Fin k, ∑ i ∈ Finset.Iio j, ∑ X : Fin k → A,
        {X : Fin k → A | X i = X j}.indicator (fun X => ∏ l, μ (X l)) X := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
    _ ≤ ∑ j : Fin k, ∑ i ∈ Finset.Iio j, c := by
        refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i hi => ?_))
        exact pair_bound k μ hμ c hc i j (ne_of_lt (Finset.mem_Iio.1 hi))
    _ = (∑ j : Fin k, (j.val : ℝ)) * c := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp

theorem sum_fin_val (k : ℕ) : (∑ j : Fin k, (j.val : ℝ)) * 2 = k * (k - 1) := by
  have h := Finset.sum_range_id_mul_two k
  have h2 : (∑ j : Fin k, (j.val : ℝ)) = ∑ i ∈ Finset.range k, (i : ℝ) :=
    Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) k
  rw [h2]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (((∑ i ∈ Finset.range k, i) * 2 : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub hk] at this
    exact this


theorem gain_one {A B O : Type} [Fintype A] [Fintype B] (k : ℕ) (hk₁ : 1 ≤ k)
    (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) (ν : B → ℝ) (hν : ν ∈ stdSimplex ℝ B)
    (hμk : ∀ x, μ x < (k : ℝ)⁻¹ ^ 2) (hνk : ∀ y, ν y < (k : ℝ)⁻¹ ^ 2) :
    1 / (k : ℝ) ≤ P.hybridProb μ ν k - P.hybridProb μ ν 0 := by
  classical
  set c : ℝ := (k : ℝ)⁻¹ ^ 2 with hcdef
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk₁
  let f : (Fin k → A) → ℝ := fun X => ∏ l, μ (X l)
  let g : (Fin k → B) → ℝ := fun Y => ∏ l, ν (Y l)
  have hf1 : ∑ X, f X = 1 := sum_pow_eq_one k μ hμ
  have hg1 : ∑ Y, g Y = 1 := sum_pow_eq_one k ν hν
  have hfn : ∀ X, 0 ≤ f X := fun X => Finset.prod_nonneg (fun l _ => hμ.1 _)
  have hgn : ∀ Y, 0 ≤ g Y := fun Y => Finset.prod_nonneg (fun l _ => hν.1 _)
  have hW : ∀ XY : (Fin k → A) × (Fin k → B), 0 ≤ f XY.1 * g XY.2 :=
    fun XY => mul_nonneg (hfn _) (hgn _)
  have hN := sum_fin_val k
  -- p_k lower bound
  have hpk : (1 : ℝ) - (∑ j : Fin k, (j.val : ℝ)) * c ≤ P.hybridProb μ ν k := by
    have h1 : mass (fun p : (Fin k → A) × (Fin k → B) => f p.1 * g p.2)
        {p | p.1 ∈ {X : Fin k → A | Function.Injective X}} ≤ P.hybridProb μ ν k := by
      unfold hybridProb
      refine mass_mono _ hW ?_
      intro p hp
      exact alice_forces_of_inj P p.1 hp p.2
    rw [mass_left, hg1, mul_one] at h1
    have h2 := noninj_bound k μ hμ c (fun x => (hμk x).le)
    have h3 : ∑ X, {X : Fin k → A | Function.Injective X}.indicator f X
        + ∑ X, {X : Fin k → A | ¬ Function.Injective X}.indicator f X = 1 := by
      rw [← Finset.sum_add_distrib, ← hf1]
      refine Finset.sum_congr rfl (fun X _ => ?_)
      exact congrFun (Set.indicator_self_add_compl {X : Fin k → A | Function.Injective X} f) X
    linarith
  have hp0 : P.hybridProb μ ν 0 ≤ (∑ j : Fin k, (j.val : ℝ)) * c := by
    have h1 : P.hybridProb μ ν 0 ≤ mass (fun p : (Fin k → A) × (Fin k → B) => f p.1 * g p.2)
        {p | p.2 ∈ {Y : Fin k → B | ¬ Function.Injective Y}} := by
      unfold hybridProb
      refine mass_mono _ hW ?_
      intro p hp hinj
      exact not_alice_forces_of_inj P p.1 p.2 hinj hp
    rw [mass_right, hf1, one_mul] at h1
    exact h1.trans (noninj_bound k ν hν c (fun x => (hνk x).le))
  have hfin : (1 : ℝ) - 2 * ((∑ j : Fin k, (j.val : ℝ)) * c) = 1 / (k : ℝ) := by
    have : (∑ j : Fin k, (j.val : ℝ)) * c * 2 = (k - 1) / k := by
      rw [mul_assoc, mul_comm c 2, ← mul_assoc, hN, hcdef]
      field_simp
    rw [mul_comm, this]
    field_simp
    ring
  linarith

theorem gain_two {A B O : Type} [Fintype A] [Fintype B] (k : ℕ) (hk₁ : 1 ≤ k)
    (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (μ : A → ℝ) (ν : B → ℝ)
    (h : 1 / (k : ℝ) ≤ P.hybridProb μ ν k - P.hybridProb μ ν 0) :
    ∃ i : Fin k,
        (k : ℝ)⁻¹ ^ 2 ≤ P.hybridProb μ ν (i.val + 1) - P.hybridProb μ ν i.val := by
  by_contra hcon
  push Not at hcon
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk₁
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk₁⟩, Finset.mem_univ _⟩
  have hs : ∑ i : Fin k, (P.hybridProb μ ν (i.val + 1) - P.hybridProb μ ν i.val)
      = P.hybridProb μ ν k - P.hybridProb μ ν 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => P.hybridProb μ ν (i + 1) - P.hybridProb μ ν i) k]
    exact Finset.sum_range_sub (fun i => P.hybridProb μ ν i) k
  have hlt := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hcon i)
  rw [hs] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have : (k : ℝ) * (k : ℝ)⁻¹ ^ 2 = 1 / k := by field_simp
  linarith

end Dev.Hybrid

theorem chk_hybrid_gain {A B O : Type} [Fintype A] [Fintype B] [Fintype O] (R : A → B → O → Prop)
    (hR : IsTotal R) (k : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ min (Fintype.card A) (Fintype.card B))
    (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (hP : P.SolvesOn (OneOut k R) Set.univ Set.univ)
    (μ : A → ℝ) (hμ : μ ∈ stdSimplex ℝ A) (ν : B → ℝ) (hν : ν ∈ stdSimplex ℝ B)
    (hμk : ∀ x, μ x < (k : ℝ)⁻¹ ^ 2) (hνk : ∀ y, ν y < (k : ℝ)⁻¹ ^ 2) :
    1 / (k : ℝ) ≤ P.hybridProb μ ν k - P.hybridProb μ ν 0 ∧
      ∃ i : Fin k,
        (k : ℝ)⁻¹ ^ 2 ≤ P.hybridProb μ ν (i.val + 1) - P.hybridProb μ ν i.val := by
  have h := Dev.Hybrid.gain_one k hk₁ P μ hμ ν hν hμk hνk
  exact ⟨h, Dev.Hybrid.gain_two k hk₁ P μ ν h⟩

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_hybrid_gain := @OneOfManyCC.chk_hybrid_gain
