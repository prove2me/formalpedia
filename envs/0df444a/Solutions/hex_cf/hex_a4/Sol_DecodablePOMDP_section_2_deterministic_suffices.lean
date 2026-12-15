-- Prove2me | solution 1 for DecodablePOMDP.section_2_deterministic_suffices
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:56:35.098736+00:00
-- url     : https://prove2.me/submissions/3e72e81a-f104-49b8-a785-a49490432029

import Mathlib
import Definitions.hex_96.hex_9c.Def_DecodablePOMDP_Value

open CalibratedCE.Forecast DecodablePOMDP

namespace DP2

variable {S A O : Type} [Fintype S] [Fintype A] [Fintype O]

lemma joint_congr (P : POMDP S A O) (h : ℕ) (β : S → ℝ) (π π' : PolicyFn A O) :
    ∀ t, (∀ t' < t, π t' = π' t') → ∀ (hist : Hist A O t) s,
      jointFrom P h β π t hist s = jointFrom P h β π' t hist s
  | 0, _, _, _ => rfl
  | t+1, hπ, hist, s => by
    simp only [jointFrom]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [joint_congr P h β π π' t (fun t' ht' => hπ t' (by omega)), hπ t (by omega)]

noncomputable def term (P : POMDP S A O) (π : PolicyFn A O) (t : ℕ) : ℝ :=
  ∑ hist : Hist A O (t + 1), ∑ s,
    jointFrom P 1 P.μ₁ π (t + 1) hist s * P.r (1 + t + 1) (hist 0).2

lemma value_eq (P : POMDP S A O) (π : PolicyFn A O) :
    value P π = ∑ t ∈ Finset.range (P.H - 1), term P π t := rfl

lemma value_congr (P : POMDP S A O) (π π' : PolicyFn A O)
    (hπ : ∀ t < P.H - 1, π t = π' t) : value P π = value P π' := by
  rw [value_eq, value_eq]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  unfold term
  simp only [joint_congr P 1 P.μ₁ π π' (t+1) (fun t' ht'' => hπ t' (by omega))]

def key (m : ℕ) : (j : ℕ) → Hist A O (m + j + 1) → Hist A O m × A
  | 0, hist => (Fin.tail hist, (hist 0).1)
  | j+1, hist => key m j (Fin.tail hist)

lemma joint_base (P : POMDP S A O) (π : PolicyFn A O) (m : ℕ) (κ : Hist A O m → A → ℝ)
    (hist : Hist A O (m + 1)) (s : S) :
    jointFrom P 1 P.μ₁ (Function.update π m κ) (m+1) hist s =
      κ (Fin.tail hist) (hist 0).1 *
        jointFrom P 1 P.μ₁ (Function.update π m (fun _ _ => 1)) (m+1) hist s := by
  simp only [jointFrom, Function.update_self]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [joint_congr P 1 P.μ₁ (Function.update π m κ) (Function.update π m (fun _ _ => 1)) m
    (fun t' ht' => by
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])]
  ring

lemma joint_step (P : POMDP S A O) (π₁ π₂ : PolicyFn A O) (n : ℕ) (hπ : π₁ n = π₂ n) (c : ℝ)
    (hist : Hist A O (n + 1)) (s : S)
    (hx : ∀ x, jointFrom P 1 P.μ₁ π₁ n (Fin.tail hist) x =
      c * jointFrom P 1 P.μ₁ π₂ n (Fin.tail hist) x) :
    jointFrom P 1 P.μ₁ π₁ (n+1) hist s = c * jointFrom P 1 P.μ₁ π₂ (n+1) hist s := by
  simp only [jointFrom]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hx x, hπ]
  ring

lemma joint_factor (P : POMDP S A O) (π : PolicyFn A O) (m : ℕ) (κ : Hist A O m → A → ℝ) :
    ∀ j (hist : Hist A O (m + j + 1)) s,
      jointFrom P 1 P.μ₁ (Function.update π m κ) (m+j+1) hist s =
        κ (key m j hist).1 (key m j hist).2 *
          jointFrom P 1 P.μ₁ (Function.update π m (fun _ _ => 1)) (m+j+1) hist s
  | 0, hist, s => joint_base P π m κ hist s
  | j+1, hist, s =>
    joint_step P (Function.update π m κ) (Function.update π m (fun _ _ => 1)) (m+j+1)
      (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
      (κ (key m j (Fin.tail hist)).1 (key m j (Fin.tail hist)).2) hist s
      (fun x => joint_factor P π m κ j (Fin.tail hist) x)

def Aff (m : ℕ) (F : (Hist A O m → A → ℝ) → ℝ) : Prop :=
  ∃ (c : ℝ) (G : Hist A O m → A → ℝ), ∀ κ, F κ = c + ∑ h, ∑ a, κ h a * G h a

lemma aff_const (m : ℕ) (c : ℝ) : Aff (A := A) (O := O) m (fun _ => c) :=
  ⟨c, fun _ _ => 0, by simp⟩

lemma aff_add (m : ℕ) (F F' : (Hist A O m → A → ℝ) → ℝ) (h : Aff m F) (h' : Aff m F') :
    Aff m (fun κ => F κ + F' κ) := by
  obtain ⟨c, G, hG⟩ := h
  obtain ⟨c', G', hG'⟩ := h'
  refine ⟨c + c', fun h a => G h a + G' h a, fun κ => ?_⟩
  simp only [hG, hG', mul_add, Finset.sum_add_distrib]
  ring

lemma aff_sum (m : ℕ) (s : Finset ℕ) (F : ℕ → (Hist A O m → A → ℝ) → ℝ)
    (h : ∀ t ∈ s, Aff m (F t)) : Aff m (fun κ => ∑ t ∈ s, F t κ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aff_const m 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact aff_add m _ _ (h a (Finset.mem_insert_self a s))
      (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

lemma aff_key (m : ℕ) {X : Type} [Fintype X] (k : X → Hist A O m × A) (W : X → ℝ) :
    Aff m (fun κ => ∑ x, κ (k x).1 (k x).2 * W x) := by
  classical
  refine ⟨0, fun h a => ∑ x, if k x = (h, a) then W x else 0, fun κ => ?_⟩
  have h1 : ∀ x, κ (k x).1 (k x).2 * W x =
      ∑ h, ∑ a, (if k x = (h, a) then κ h a * W x else 0) := by
    intro x
    rw [← Fintype.sum_prod_type (f := fun p : Hist A O m × A =>
      if k x = p then κ p.1 p.2 * W x else 0)]
    simp [Finset.sum_ite_eq]
  simp only [h1, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma aff_max [Nonempty A] [DecidableEq A] (m : ℕ) (F : (Hist A O m → A → ℝ) → ℝ)
    (hF : Aff m F) : ∃ σ : Hist A O m → A, ∀ κ, (∀ h, IsDist (κ h)) →
      F κ ≤ F (fun h a => if a = σ h then 1 else 0) := by
  obtain ⟨c, G, hG⟩ := hF
  have hex : ∀ h, ∃ a0, ∀ a, G h a ≤ G h a0 := fun h => Finite.exists_max (G h)
  choose σ hσ using hex
  refine ⟨σ, fun κ hκ => ?_⟩
  rw [hG, hG]
  refine add_le_add le_rfl (Finset.sum_le_sum fun h _ => ?_)
  calc ∑ a, κ h a * G h a ≤ ∑ a, κ h a * G h (σ h) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hσ h a) ((hκ h).1 a)
    _ = G h (σ h) := by rw [← Finset.sum_mul, (hκ h).2, one_mul]
    _ = ∑ a, (if a = σ h then 1 else 0) * G h a := by simp

lemma point_dist [DecidableEq A] (a0 : A) : IsDist (fun a : A => if a = a0 then (1:ℝ) else 0) :=
  ⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩

lemma aff_value (P : POMDP S A O) (π : PolicyFn A O) (m : ℕ) :
    Aff m (fun κ => value P (Function.update π m κ)) := by
  simp only [value_eq]
  apply aff_sum
  intro t _
  by_cases htm : t < m
  · have : (fun κ : Hist A O m → A → ℝ => term P (Function.update π m κ) t) =
        fun _ => term P (Function.update π m (fun _ _ => 1)) t := by
      funext κ
      unfold term
      simp only [joint_congr P 1 P.μ₁ (Function.update π m κ)
        (Function.update π m (fun _ _ => 1)) (t+1) (fun t' ht' => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)])]
    rw [this]
    exact aff_const m _
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 htm)
    have : (fun κ : Hist A O m → A → ℝ => term P (Function.update π m κ) (m + j)) =
        fun κ => ∑ hist : Hist A O (m + j + 1), κ (key m j hist).1 (key m j hist).2 *
          ∑ s, jointFrom P 1 P.μ₁ (Function.update π m (fun _ _ => 1)) (m+j+1) hist s *
            P.r (1 + (m + j) + 1) (hist 0).2 := by
      funext κ
      unfold term
      refine Finset.sum_congr rfl fun hist _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [joint_factor P π m κ j hist s, mul_assoc]
    rw [this]
    exact aff_key m (key m j) _

lemma derand [Nonempty A] [DecidableEq A] (P : POMDP S A O) (π : PolicyFn A O)
    (hπ : IsRandPolicy π) : ∀ m, ∃ π' : PolicyFn A O, IsRandPolicy π' ∧
      (∀ t < m, ∃ σt : Hist A O t → A, π' t = fun hist a => if a = σt hist then 1 else 0) ∧
      value P π ≤ value P π'
  | 0 => ⟨π, hπ, fun t ht => absurd ht (Nat.not_lt_zero t), le_refl _⟩
  | m+1 => by
    obtain ⟨π', hπ', hdet, hval⟩ := derand P π hπ m
    obtain ⟨σ, hσ⟩ := aff_max m _ (aff_value P π' m)
    refine ⟨Function.update π' m (fun h a => if a = σ h then 1 else 0), ?_, ?_, ?_⟩
    · intro t hist
      rcases eq_or_ne t m with rfl | hne
      · rw [Function.update_self]
        exact point_dist _
      · rw [Function.update_of_ne hne]
        exact hπ' t hist
    · intro t ht
      rcases eq_or_ne t m with rfl | hne
      · exact ⟨σ, Function.update_self ..⟩
      · rw [Function.update_of_ne hne]
        exact hdet t (by omega)
    · have := hσ (π' m) (fun h => hπ' m h)
      simp only [Function.update_eq_self] at this
      exact hval.trans this

lemma toRand_rand [DecidableEq A] (σ : DetPolicyFn A O) : IsRandPolicy (toRand σ) :=
  fun t hist => point_dist (σ t hist)

noncomputable def extPol [Nonempty A] (H : ℕ) (ρ : (t : Fin H) → Hist A O t.val → A) :
    DetPolicyFn A O :=
  fun t hist => if h : t < H then ρ ⟨t, h⟩ hist else Classical.arbitrary A

lemma extPol_apply [Nonempty A] (H : ℕ) (ρ : (t : Fin H) → Hist A O t.val → A) (t : ℕ)
    (ht : t < H) : extPol H ρ t = ρ ⟨t, ht⟩ := by
  funext hist
  simp [extPol, ht]

lemma exists_best [Nonempty A] [DecidableEq A] (P : POMDP S A O) :
    ∃ ρ0 : (t : Fin P.H) → Hist A O t.val → A, ∀ ρ,
      value P (toRand (extPol P.H ρ)) ≤ value P (toRand (extPol P.H ρ0)) :=
  Finite.exists_max (fun ρ : (t : Fin P.H) → Hist A O t.val → A =>
    value P (toRand (extPol P.H ρ)))

lemma value_restr [Nonempty A] [DecidableEq A] (P : POMDP S A O) (σ : DetPolicyFn A O) :
    value P (toRand σ) = value P (toRand (extPol P.H (fun t hist => σ t.val hist))) := by
  apply value_congr
  intro t ht
  have ht' : t < P.H := by omega
  funext hist a
  simp only [toRand]
  rw [extPol_apply P.H _ t ht']

lemma value_det [Nonempty A] [DecidableEq A] (P : POMDP S A O) (π' : PolicyFn A O)
    (σt : ∀ t, t < P.H → Hist A O t → A)
    (hσt : ∀ t (ht : t < P.H), π' t = fun hist a => if a = σt t ht hist then 1 else 0) :
    value P π' = value P (toRand (extPol P.H (fun t hist => σt t.val t.isLt hist))) := by
  apply value_congr
  intro t ht
  have ht' : t < P.H := by omega
  rw [hσt t ht']
  funext hist a
  simp only [toRand]
  rw [extPol_apply P.H _ t ht']

end DP2

theorem solution {S A O : Type} [Fintype S] [Fintype A] [Fintype O]
    [DecidableEq A] [Nonempty A] (P : POMDP S A O) (hP : P.IsValid) :
    (∃ σ : DetPolicyFn A O, value P (toRand σ) = optValue P) ∧
    ∀ σ : DetPolicyFn A O, value P (toRand σ) ≤ optValue P := by
  classical
  obtain ⟨ρ0, hρ0⟩ := DP2.exists_best P
  have hdet : ∀ σ : DetPolicyFn A O,
      value P (toRand σ) ≤ value P (toRand (DP2.extPol P.H ρ0)) := by
    intro σ
    rw [DP2.value_restr P σ]
    exact hρ0 _
  have hrand : ∀ π : PolicyFn A O, IsRandPolicy π →
      value P π ≤ value P (toRand (DP2.extPol P.H ρ0)) := by
    intro π hπ
    obtain ⟨π', _, hd, hval⟩ := DP2.derand P π hπ P.H
    choose σt hσt using hd
    rw [DP2.value_det P π' σt hσt] at hval
    exact hval.trans (hρ0 _)
  have hbdd : BddAbove (Set.range fun π : {π : PolicyFn A O // IsRandPolicy π} =>
      valueFrom P 1 P.μ₁ π.1) := by
    refine ⟨value P (toRand (DP2.extPol P.H ρ0)), ?_⟩
    rintro _ ⟨π, rfl⟩
    exact hrand π.1 π.2
  have hle : ∀ σ : DetPolicyFn A O, value P (toRand σ) ≤ optValue P := fun σ =>
    le_ciSup hbdd ⟨toRand σ, DP2.toRand_rand σ⟩
  refine ⟨⟨DP2.extPol P.H ρ0, le_antisymm (hle _) ?_⟩, hle⟩
  haveI : Nonempty {π : PolicyFn A O // IsRandPolicy π} :=
    ⟨⟨toRand (DP2.extPol P.H ρ0), DP2.toRand_rand _⟩⟩
  exact ciSup_le fun π => hrand π.1 π.2
