-- Prove2me | solution 1 for KidneyCore.transport_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:04:02.48454+00:00
-- url     : https://prove2.me/submissions/f8f48e7f-915d-4e60-a6c6-aaad333fda55

import Theorems.hex_61.hex_c2.Thm_CombOpt_Circulation_theorem_3_17

open CombOpt.Circulation Classical
noncomputable section

namespace KFR

variable {Org Θ : Type*} [Fintype Org] [Fintype Θ]

abbrev Node (Org Θ : Type*) := Option (Θ ⊕ (Org ⊕ Unit))
abbrev Arc (Org Θ : Type*) := Θ ⊕ ((Org × Θ) ⊕ (Org ⊕ (Org ⊕ Unit)))

def tailF : Arc Org Θ → Node Org Θ
  | Sum.inl _ => none
  | Sum.inr (Sum.inl q) => some (Sum.inl q.2)
  | Sum.inr (Sum.inr (Sum.inl i)) => some (Sum.inr (Sum.inl i))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => some (Sum.inr (Sum.inl i))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => some (Sum.inr (Sum.inr ()))

def headF : Arc Org Θ → Node Org Θ
  | Sum.inl θ => some (Sum.inl θ)
  | Sum.inr (Sum.inl q) => some (Sum.inr (Sum.inl q.1))
  | Sum.inr (Sum.inr (Sum.inl _)) => some (Sum.inr (Sum.inr ()))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => none
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => none

def net : MultiDigraph (Node Org Θ) (Arc Org Θ) := ⟨tailF, headF⟩

theorem excess_eq (x : Arc Org Θ → ℝ) (v : Node Org Θ) :
    excess (net : MultiDigraph (Node Org Θ) (Arc Org Θ)) x v =
      (∑ e, if headF e = v then x e else 0) - ∑ e, if tailF e = v then x e else 0 := by
  unfold excess
  rw [Finset.sum_filter, Finset.sum_filter]
  rfl

theorem excess_s (x : Arc Org Θ → ℝ) :
    excess (net : MultiDigraph (Node Org Θ) (Arc Org Θ)) x none =
      ((∑ i, x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) + x (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) -
        ∑ θ, x (Sum.inl θ) := by
  rw [excess_eq]
  simp [Fintype.sum_sum_type, headF, tailF]

theorem excess_cls (x : Arc Org Θ → ℝ) (θ : Θ) :
    excess (net : MultiDigraph (Node Org Θ) (Arc Org Θ)) x (some (Sum.inl θ)) =
      x (Sum.inl θ) - ∑ i, x (Sum.inr (Sum.inl (i, θ))) := by
  rw [excess_eq]
  simp [Fintype.sum_sum_type, headF, tailF, Fintype.sum_prod_type]

theorem excess_org (x : Arc Org Θ → ℝ) (i : Org) :
    excess (net : MultiDigraph (Node Org Θ) (Arc Org Θ)) x (some (Sum.inr (Sum.inl i))) =
      (∑ θ, x (Sum.inr (Sum.inl (i, θ)))) -
        (x (Sum.inr (Sum.inr (Sum.inl i))) + x (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) := by
  rw [excess_eq]
  simp [Fintype.sum_sum_type, headF, tailF, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem excess_t (x : Arc Org Θ → ℝ) :
    excess (net : MultiDigraph (Node Org Θ) (Arc Org Θ)) x (some (Sum.inr (Sum.inr ()))) =
      (∑ i, x (Sum.inr (Sum.inr (Sum.inl i)))) - x (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by
  rw [excess_eq]
  simp [Fintype.sum_sum_type, headF, tailF]

theorem flow_round (S : Θ → ℕ) (n : Org → Θ → ℕ) (b : Org → ℕ) (F : Org → Θ → ℝ)
    (hF0 : ∀ i θ, 0 ≤ F i θ) (hFn : ∀ i θ, F i θ ≤ n i θ) (hFS : ∀ θ, ∑ i, F i θ = S θ) :
    ∃ m : Org → Θ → ℕ, (∀ i θ, m i θ ≤ n i θ) ∧ (∀ θ, ∑ i, m i θ = S θ) ∧
      ((∑ i, (b i - ∑ θ, m i θ : ℕ) : ℕ) : ℝ) ≤
        (∑ i, max 0 ((b i : ℝ) - ∑ θ, F i θ)) + 1 := by
  set X : Org → ℝ := fun i => ∑ θ, F i θ with hXdef
  set mn : Org → ℝ := fun i => min (b i : ℝ) (X i) with hmndef
  have hX0 : ∀ i, 0 ≤ X i := fun i => Finset.sum_nonneg fun θ _ => hF0 i θ
  have hmn0 : ∀ i, 0 ≤ mn i := fun i => le_min (Nat.cast_nonneg _) (hX0 i)
  set P0 : ℤ := ⌊∑ i, mn i⌋ with hP0
  let lo : Arc Org Θ → EReal := fun e => match e with
    | Sum.inl θ => ((S θ : ℝ) : EReal)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => ((P0 : ℝ) : EReal)
    | _ => 0
  let hi : Arc Org Θ → EReal := fun e => match e with
    | Sum.inl θ => ((S θ : ℝ) : EReal)
    | Sum.inr (Sum.inl q) => ((n q.1 q.2 : ℝ) : EReal)
    | Sum.inr (Sum.inr (Sum.inl i)) => ((b i : ℝ) : EReal)
    | _ => ⊤
  let x : Arc Org Θ → ℝ := fun e => match e with
    | Sum.inl θ => S θ
    | Sum.inr (Sum.inl q) => F q.1 q.2
    | Sum.inr (Sum.inr (Sum.inl i)) => mn i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => X i - mn i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => ∑ i, mn i
  have hcirc : IsCirculation (net : MultiDigraph (Node Org Θ) (Arc Org Θ)) x := by
    intro v
    rcases v with _ | (θ | (i | u))
    · rw [excess_s]
      simp only [x]
      have : ∑ θ, (S θ : ℝ) = ∑ i, X i := by
        simp only [hXdef]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun θ _ => (hFS θ).symm
      rw [this, Finset.sum_sub_distrib]; ring
    · rw [excess_cls]; simp only [x]; rw [hFS]; ring
    · rw [excess_org]; simp only [x, hXdef]; ring
    · rw [excess_t]; simp only [x]; ring
  have hbd : ∀ e, lo e ≤ (x e : EReal) ∧ (x e : EReal) ≤ hi e := by
    intro e
    rcases e with θ | (q | (i | (i | u)))
    · simp [lo, hi, x]
    · simp only [lo, hi, x]
      exact ⟨EReal.coe_le_coe_iff.2 (hF0 _ _), EReal.coe_le_coe_iff.2 (hFn _ _)⟩
    · simp only [lo, hi, x]
      exact ⟨EReal.coe_le_coe_iff.2 (hmn0 i), EReal.coe_le_coe_iff.2 (min_le_left _ _)⟩
    · simp only [lo, hi, x]
      exact ⟨EReal.coe_le_coe_iff.2 (by linarith [min_le_right (b i : ℝ) (X i)]), le_top⟩
    · simp only [lo, hi, x]
      exact ⟨EReal.coe_le_coe_iff.2 (Int.floor_le _), le_top⟩
  have hlo : ∀ e, lo e ≠ ⊤ := by
    intro e; rcases e with θ | (q | (i | (i | u))) <;> simp only [lo] <;>
      first | exact EReal.coe_ne_top _ | simp
  have hhi : ∀ e, hi e ≠ ⊥ := by
    intro e; rcases e with θ | (q | (i | (i | u))) <;> simp only [hi] <;>
      first | exact EReal.coe_ne_bot _ | simp
  have hlohi : ∀ e, lo e ≤ hi e := fun e => (hbd e).1.trans (hbd e).2
  have hIlo : IsIntegralBound lo := by
    intro e _ _
    rcases e with θ | (q | (i | (i | u)))
    · exact ⟨S θ, by simp [lo]⟩
    · exact ⟨0, by simp [lo]⟩
    · exact ⟨0, by simp [lo]⟩
    · exact ⟨0, by simp [lo]⟩
    · exact ⟨P0, by simp [lo]⟩
  have hIhi : IsIntegralBound hi := by
    intro e h1 _
    rcases e with θ | (q | (i | (i | u)))
    · exact ⟨S θ, by simp [hi]⟩
    · exact ⟨n q.1 q.2, by simp [hi]⟩
    · exact ⟨b i, by simp [hi]⟩
    · exact absurd rfl h1
    · exact absurd rfl h1
  obtain ⟨hreal, hint⟩ := theorem_3_17 (net : MultiDigraph (Node Org Θ) (Arc Org Θ)) lo hi hlo hhi hlohi
  have hcut := hreal.1 ⟨x, hcirc, hbd⟩
  obtain ⟨z, hzint, hzcirc, hzbd⟩ := (hint hIlo hIhi).2 hcut
  -- facts
  have hzm : ∀ i θ, ∃ k : ℕ, z (Sum.inr (Sum.inl (i, θ))) = k ∧ k ≤ n i θ := by
    intro i θ
    obtain ⟨k, hk⟩ := hzint (Sum.inr (Sum.inl (i, θ)))
    have h1 := (hzbd (Sum.inr (Sum.inl (i, θ)))).1
    have h2 := (hzbd (Sum.inr (Sum.inl (i, θ)))).2
    simp only [lo, hi] at h1 h2
    have h1' : (0 : ℝ) ≤ z (Sum.inr (Sum.inl (i, θ))) := by exact_mod_cast h1
    have h2' : z (Sum.inr (Sum.inl (i, θ))) ≤ n i θ := by exact_mod_cast h2
    rw [hk] at h1' h2'
    have hk0 : 0 ≤ k := by exact_mod_cast h1'
    refine ⟨k.toNat, by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk0).symm, ?_⟩
    have : (k : ℝ) ≤ (n i θ : ℤ) := by exact_mod_cast h2'
    have : k ≤ (n i θ : ℤ) := by exact_mod_cast this
    omega
  choose m hmz hmn using hzm
  refine ⟨m, hmn, ?_, ?_⟩
  · intro θ
    have hc := hzcirc (some (Sum.inl θ))
    rw [excess_cls] at hc
    have hS : z (Sum.inl θ) = S θ := by
      have h1 := (hzbd (Sum.inl θ)).1
      have h2 := (hzbd (Sum.inl θ)).2
      simp only [lo, hi] at h1 h2
      exact le_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)
    have : (∑ i, (m i θ : ℝ)) = S θ := by
      rw [← hS]; simp only [← hmz]; linarith
    exact_mod_cast this
  · -- deficit bound
    set f : Org → ℝ := fun i => z (Sum.inr (Sum.inr (Sum.inl i)))
    have hfb : ∀ i, f i ≤ b i := by
      intro i; have := (hzbd (Sum.inr (Sum.inr (Sum.inl i)))).2; simp only [hi] at this
      exact_mod_cast this
    have hfm : ∀ i, f i ≤ ∑ θ, (m i θ : ℝ) := by
      intro i
      have hc := hzcirc (some (Sum.inr (Sum.inl i)))
      rw [excess_org] at hc
      have h0 := (hzbd (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))).1
      simp only [lo] at h0
      have h0' : (0 : ℝ) ≤ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) := by exact_mod_cast h0
      simp only [← hmz]
      simp only [f]; linarith
    have hft : (P0 : ℝ) ≤ ∑ i, f i := by
      have hc := hzcirc (some (Sum.inr (Sum.inr ())))
      rw [excess_t] at hc
      have h0 := (hzbd (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).1
      simp only [lo] at h0
      have h0' : (P0 : ℝ) ≤ z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) := by exact_mod_cast h0
      simp only [f]; linarith
    have hP0' : ∑ i, mn i < P0 + 1 := Int.lt_floor_add_one _
    have hterm : ∀ i, (((b i - ∑ θ, m i θ : ℕ) : ℕ) : ℝ) ≤ b i - f i := by
      intro i
      have h1 := hfm i
      have h2 := hfb i
      by_cases hle : ∑ θ, m i θ ≤ b i
      · rw [Nat.cast_sub hle]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le (by omega)]; simp; linarith
    have hmax : ∀ i, (b i : ℝ) - mn i = max 0 ((b i : ℝ) - X i) := by
      intro i; simp only [hmndef]
      rcases le_total (b i : ℝ) (X i) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
    push_cast
    calc (∑ i, (((b i - ∑ θ, m i θ : ℕ) : ℕ) : ℝ)) ≤ ∑ i, ((b i : ℝ) - f i) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ∑ i, (b i : ℝ) - ∑ i, f i := Finset.sum_sub_distrib _ _
      _ ≤ ∑ i, (b i : ℝ) - ∑ i, mn i + 1 := by linarith
      _ = (∑ i, max 0 ((b i : ℝ) - ∑ θ, F i θ)) + 1 := by
          rw [← Finset.sum_congr rfl fun i _ => hmax i, Finset.sum_sub_distrib]

end KFR

end

theorem solution {Org Θ : Type*} [Fintype Org] [Fintype Θ]
    (S : Θ → ℕ) (n : Org → Θ → ℕ) (b : Org → ℕ) (F : Org → Θ → ℝ)
    (hF0 : ∀ i θ, 0 ≤ F i θ) (hFn : ∀ i θ, F i θ ≤ n i θ) (hFS : ∀ θ, ∑ i, F i θ = S θ) :
    ∃ m : Org → Θ → ℕ, (∀ i θ, m i θ ≤ n i θ) ∧ (∀ θ, ∑ i, m i θ = S θ) ∧
      ((∑ i, (b i - ∑ θ, m i θ : ℕ) : ℕ) : ℝ) ≤
        (∑ i, max 0 ((b i : ℝ) - ∑ θ, F i θ)) + 1 :=
  KFR.flow_round S n b F hF0 hFn hFS
