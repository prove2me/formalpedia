-- Prove2me | solution 1 for ChoresWMMS.claim_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:23:03.697478+00:00
-- url     : https://prove2.me/submissions/a2d57293-2d0c-4dda-be22-ace48d41f932

import Theorems.hex_f0.hex_5f.Thm_ChoresWMMS_lemma_2

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

namespace T4

/-- Sum over the items of the Theorem 4 instance, block by block. -/
theorem sum_items {k : ℕ} (F : T4Item k → ℝ) :
    ∑ x, F x = F (Sum.inl ()) + ∑ g : Fin (k - 1),
      ((∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), F (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), F (Sum.inr ⟨g, Sum.inr q⟩)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [Fintype.sum_sum_type]

theorem sum_agents {k : ℕ} (G : T4Agent k → ℝ) :
    ∑ a, G a = ∑ g : Fin k, ∑ j : Fin ((2 ^ k) ^ g.val), G ⟨g, j⟩ := by
  rw [Fintype.sum_sigma]

/-- The dual weight of a group `j`: `λ_1 = 2`, `λ_j = 2^{-(j-2)}`. -/
def lam (j : ℕ) : ℝ := if j = 1 then 2 else 1 / 2 ^ (j - 2)

/-- The per-item lower bound `c_x`. -/
def citem (k : ℕ) : T4Item k → ℝ
  | Sum.inl _ => 2
  | Sum.inr ⟨g, Sum.inl p⟩ => if p.val < tSize k (g.val + 2) then 2 / ((2 : ℝ) ^ k) ^ (g.val + 1)
      else 0
  | Sum.inr ⟨g, Sum.inr _⟩ => 1 / ((2 : ℝ) ^ k) ^ (g.val + 1)

theorem weight_succ (k g : ℕ) : weight k (g + 2) = 2 ^ g / ((2 : ℝ) ^ k) ^ (g + 1) := by
  unfold weight; simp

theorem lam_mul_two_pow (j g : ℕ) (hj : 1 ≤ j) (hjg : j ≤ g + 1) :
    2 ≤ lam j * 2 ^ g := by
  unfold lam
  split_ifs with h
  · subst h
    have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
    linarith
  · have hj2 : 2 ≤ j := by omega
    have : (2 : ℝ) ^ g = 2 ^ (j - 2) * 2 ^ (g - (j - 2)) := by
      rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    have h1 : 1 ≤ g - (j - 2) := by omega
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (g - (j - 2)) := pow_le_pow_right₀ (by norm_num) h1

theorem lam_nonneg (j : ℕ) : 0 ≤ lam j := by
  unfold lam; split_ifs <;> positivity

theorem weight_pos (k i : ℕ) : 0 < weight k i := by
  unfold weight; split_ifs <;> positivity

/-- Every agent who may hold item `x` in an allocation better than 2-WMMS pays, weighted by
`λ`, at least `c_x`. -/
theorem citem_le (k : ℕ) (a : T4Agent k) (x : T4Item k)
    (hx : cost k (agentGroup a) x < 2 * weight k (agentGroup a)) :
    citem k x ≤ lam (agentGroup a) * cost k (agentGroup a) x := by
  have hj1 : 1 ≤ agentGroup a := by unfold agentGroup; omega
  obtain ⟨j, hj⟩ : ∃ j, j = agentGroup a := ⟨_, rfl⟩
  rw [← hj] at hx hj1 ⊢
  rcases x with u | ⟨g, p | q⟩
  · simp only [cost] at hx ⊢
    simp only [citem]
    split_ifs at hx ⊢ with h
    · subst h; unfold lam; simp
    · linarith
  · simp only [cost] at hx ⊢
    simp only [citem]
    by_cases h1 : g.val + 2 < j
    · rw [if_pos h1] at hx; linarith
    by_cases h2 : g.val + 2 = j
    · subst h2
      rw [if_neg h1, if_pos rfl] at hx ⊢
      split_ifs at hx ⊢ with h3
      · linarith
      · simp
    · rw [if_neg h1, if_neg h2]
      have hjg : j ≤ g.val + 1 := by omega
      split_ifs with h3
      · rw [weight_succ]
        have key := lam_mul_two_pow j g.val hj1 hjg
        rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
        exact key
      · exact mul_nonneg (lam_nonneg _) (weight_pos _ _).le
  · simp only [cost] at hx ⊢
    simp only [citem]
    by_cases h1 : g.val + 2 < j
    · rw [if_pos h1] at hx; linarith
    by_cases h2 : g.val + 2 = j
    · subst h2
      rw [if_neg h1, if_pos rfl]
      rw [weight_succ]
      unfold lam
      rw [if_neg (by omega)]
      rw [show g.val + 2 - 2 = g.val by omega]
      apply le_of_eq
      field_simp
    · rw [if_neg h1, if_neg h2, weight_succ]
      have hjg : j ≤ g.val + 1 := by omega
      have key := lam_mul_two_pow j g.val hj1 hjg
      rw [div_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k,
        pow_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k) (g.val + 1)]

theorem sum_fin_lt (N n : ℕ) (h : n ≤ N) (x : ℝ) :
    (∑ e : Fin N, if e.val < n then x else 0) = n * x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < n then x else 0)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have h1 : (∑ i ∈ range n, if i < n then x else 0) = ∑ i ∈ range n, x := by
    apply Finset.sum_congr rfl; intro i hi; simp [Finset.mem_range.mp hi]
  have h2 : (∑ i ∈ range d, if n + i < n then x else 0) = 0 := by
    apply Finset.sum_eq_zero; intro i _; simp
  rw [h1, h2]; simp

theorem four_le_pow (k : ℕ) (hk : 2 ≤ k) : 4 ≤ 2 ^ k := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem four_mul_le_pow (k : ℕ) : 4 * (k - 1) ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with h | h
    · interval_cases k <;> simp
    · have : 4 ≤ 2 ^ k := four_le_pow k (by omega)
      rw [pow_succ]; omega

theorem blockSum_le (k : ℕ) (hk : 2 ≤ k) (g : ℕ) :
    2 * ∑ j ∈ Ico 1 (g + 2), blockSize k j ≤ 4 * (2 ^ k) ^ g := by
  induction g with
  | zero => simp [blockSize]
  | succ g ih =>
    rw [show g + 1 + 2 = (g + 2) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have hb : blockSize k (g + 2) = 3 * (2 ^ k) ^ (g + 1) / 2 := by
      unfold blockSize; simp
    rw [hb]
    have h1 : 2 * (3 * (2 ^ k) ^ (g + 1) / 2) ≤ 3 * (2 ^ k) ^ (g + 1) := Nat.mul_div_le _ _
    have h2 : 4 * (2 ^ k) ^ g ≤ (2 ^ k) ^ (g + 1) := by
      rw [pow_succ]; have := Nat.mul_le_mul_left ((2 ^ k) ^ g) (four_le_pow k hk); linarith
    rw [show g + 1 + 1 = g + 2 by ring] at *
    omega

theorem sum_lam_weight (k : ℕ) [NeZero k] :
    ∑ a : T4Agent k, lam (agentGroup a) * weight k (agentGroup a) = k + 1 := by
  rw [sum_agents]
  simp only [agentGroup, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  have : ∀ g : Fin k, (((2 ^ k) ^ g.val : ℕ) : ℝ) * (lam (g.val + 1) * weight k (g.val + 1)) =
      if g.val = 0 then 2 else 1 := by
    intro g
    unfold lam weight
    split_ifs with h1 h2 h3
    · simp [h2]
    · omega
    · omega
    · push_cast
      field_simp
  rw [Finset.sum_congr rfl (fun g _ => this g)]
  subst hk'
  rw [Fin.sum_univ_succ]
  simp
  ring

theorem cost_nonneg (k j : ℕ) (x : T4Item k) : 0 ≤ cost k j x := by
  have := weight_pos k j
  rcases x with u | ⟨g, p | q⟩ <;> simp only [cost] <;> split_ifs <;>
    first | positivity | (have := weight_pos k (g.val + 2); positivity)

theorem tSize_bound (k : ℕ) (hk : 2 ≤ k) (g : ℕ) :
    (2 ^ k) ^ (g + 1) ≤ 2 * tSize k (g + 2) + 4 * (2 ^ k) ^ g := by
  unfold tSize
  have hS := blockSum_le k hk g
  have hev : 2 * ((2 ^ k) ^ (g + 2 - 1) / 2) = (2 ^ k) ^ (g + 2 - 1) := by
    apply Nat.mul_div_cancel'
    apply Dvd.dvd.pow _ (by omega)
    exact dvd_pow_self 2 (by omega)
  rw [show g + 2 - 1 = g + 1 by omega] at hev ⊢
  omega

theorem block_term (k : ℕ) (hk : 2 ≤ k) (g : Fin (k - 1)) :
    2 - 4 / (2 : ℝ) ^ k ≤
      (∑ p : Fin ((2 ^ k) ^ (g.val + 1) / 2), citem k (Sum.inr ⟨g, Sum.inl p⟩)) +
        ∑ q : Fin ((2 ^ k) ^ (g.val + 1)), citem k (Sum.inr ⟨g, Sum.inr q⟩) := by
  simp only [citem]
  have hts : tSize k (g.val + 2) ≤ (2 ^ k) ^ (g.val + 1) / 2 := by
    unfold tSize
    rw [show g.val + 2 - 1 = g.val + 1 by omega]
    exact Nat.sub_le _ _
  rw [sum_fin_lt _ _ hts]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb := tSize_bound k hk g.val
  have hb' : ((2 ^ k) ^ (g.val + 1) : ℝ) ≤ 2 * (tSize k (g.val + 2) : ℝ) + 4 * (2 ^ k) ^ g.val := by
    exact_mod_cast hb
  have hD : (0 : ℝ) < (2 ^ k) ^ (g.val + 1) := by positivity
  push_cast
  rw [mul_one_div_cancel hD.ne']
  have : (4 : ℝ) / 2 ^ k = 4 * (2 ^ k) ^ g.val / (2 ^ k) ^ (g.val + 1) := by
    rw [pow_succ]; field_simp
  rw [this]
  have h2 : (tSize k (g.val + 2) : ℝ) * (2 / (2 ^ k) ^ (g.val + 1)) =
      2 * (tSize k (g.val + 2) : ℝ) / (2 ^ k) ^ (g.val + 1) := by ring
  rw [h2]
  have h3 : 1 - 4 * (2 ^ k : ℝ) ^ g.val / (2 ^ k) ^ (g.val + 1) ≤
      2 * (tSize k (g.val + 2) : ℝ) / (2 ^ k) ^ (g.val + 1) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hD]; linarith
  linarith

end T4

open T4 in
/-- The dual-weight argument: no allocation of the Theorem 4 instance is better than
`(2 − ϵ)`-WMMS, provided every WMMS equals the weight. -/
theorem t4_dual (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k] (hk : 4 / ϵ ^ 2 < k)
    (hW : ∀ a, WMMS (thm4Instance k) a = (thm4Instance k).w a) :
    NoAllocationBetterThan (thm4Instance k) (2 - ϵ) := by
  intro A β hβ hA
  have hk5 : (4 : ℝ) < k := by
    have : 4 < 4 / ϵ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  set I := thm4Instance k with hI
  have hcost : ∀ a, I.cost a (bundle A a) ≤ β * I.w a := fun a => by
    have := hA a; rwa [hW a] at this
  have hvn : ∀ a x, 0 ≤ I.v a x := fun a x => cost_nonneg k _ x
  -- each item is held by an agent paying less than twice her weight
  have hheld : ∀ x, citem k x ≤ lam (agentGroup (A x)) * I.v (A x) x := by
    intro x
    apply citem_le
    have h1 : I.v (A x) x ≤ I.cost (A x) (bundle A (A x)) := by
      unfold Instance.cost bundle
      apply Finset.single_le_sum (f := fun e => I.v (A x) e) (fun e _ => hvn _ e)
      simp
    have h2 := hcost (A x)
    have hw : 0 < I.w (A x) := weight_pos _ _
    show I.v (A x) x < 2 * I.w (A x)
    nlinarith
  have hsum1 : ∑ x, citem k x ≤ β * (k + 1) := by
    calc ∑ x, citem k x ≤ ∑ x, lam (agentGroup (A x)) * I.v (A x) x :=
          Finset.sum_le_sum (fun x _ => hheld x)
      _ = ∑ a, lam (agentGroup a) * I.cost a (bundle A a) := by
          unfold Instance.cost bundle
          rw [← Finset.sum_fiberwise_of_maps_to (g := A) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.mem_filter] at hx
          rw [hx.2]
      _ ≤ ∑ a, lam (agentGroup a) * (β * I.w a) :=
          Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hcost a) (lam_nonneg _))
      _ = β * ∑ a : T4Agent k, lam (agentGroup a) * weight k (agentGroup a) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          show lam (agentGroup a) * (β * weight k (agentGroup a)) = _
          ring
      _ = β * (k + 1) := by rw [sum_lam_weight]
  have hsum2 : (2 - ϵ) * (k + 1) ≤ ∑ x, citem k x := by
    rw [sum_items]
    have hT := Finset.sum_le_sum (fun g (_ : g ∈ (univ : Finset (Fin (k - 1)))) => block_term k hk2 g)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hT
    have hc : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at hT
    have h4 : (4 * (k - 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast four_mul_le_pow k
    rw [hc] at h4
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    have h5 : ((k : ℝ) - 1) * (4 / 2 ^ k) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hpow]; linarith
    have hεk : 4 < ϵ * k := by
      have h6 : 4 / ϵ < ϵ * k := by
        have : 4 / ϵ ^ 2 * ϵ < (k : ℝ) * ϵ := mul_lt_mul_of_pos_right hk hϵ0
        have e : 4 / ϵ ^ 2 * ϵ = 4 / ϵ := by field_simp
        linarith
      have h7 : 4 < 4 / ϵ := by rw [lt_div_iff₀ hϵ0]; linarith
      linarith
    have hcit : citem k (Sum.inl ()) = 2 := rfl
    rw [hcit]
    nlinarith
  have : β * (k + 1) < (2 - ϵ) * (k + 1) := by
    apply mul_lt_mul_of_pos_right hβ; positivity
  linarith

end ChoresWMMS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace ChoresWMMS

open Finset

namespace C13

open T4

variable {k : ℕ}

theorem phi_le_one (X : FractionalAllocation (T4Agent k) (T4Item k)) (i : ℕ) (x : T4Item k) :
    ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = i), X.f a x ≤ 1 := by
  calc _ ≤ ∑ a, X.f a x :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => X.nonneg a x)
    _ = 1 := X.sum_one x

theorem phi_eq_one (X : FractionalAllocation (T4Agent k) (T4Item k)) (i : ℕ) (x : T4Item k)
    (h : ∀ a : T4Agent k, agentGroup a ≠ i → X.f a x = 0) :
    ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = i), X.f a x = 1 := by
  rw [← X.sum_one x, Finset.sum_filter]
  apply sum_congr rfl
  intro a _
  split_ifs with h'
  · rfl
  · rw [h a h']

theorem grp_cost (X : FractionalAllocation (T4Agent k) (T4Item k)) (i : ℕ) :
    ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = i), fracCost (thm4Instance k) X a =
      ∑ x, cost k i x * ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = i), X.f a x := by
  unfold fracCost
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro a ha
  simp only [mem_filter] at ha
  show cost k (agentGroup a) x * _ = _
  rw [ha.2]

theorem grp_const (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) (c : ℝ) :
    ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = i), c = ((2 : ℝ) ^ k) ^ (i - 1) * c := by
  rw [Finset.sum_filter, sum_agents]
  rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin k)]
  · rw [Finset.sum_congr rfl (fun (j : Fin ((2 ^ k) ^ (i - 1))) _ => if_pos
      (show agentGroup (⟨⟨i - 1, by omega⟩, j⟩ : T4Agent k) = i by simp only [agentGroup]; omega))]
    simp
  · intro g _ hg
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    simp only [agentGroup]
    intro h
    apply hg
    ext
    simp only
    omega
  · intro h; exact absurd (mem_univ _) h

theorem isM2_inB (i : ℕ) (x : T4Item k) (h : isM2 i x = true) : inB (i + 1) x = true := by
  rcases x with u | ⟨g, p | q⟩
  · simp [isM2] at h
  · simp [isM2] at h
  · simp only [isM2, decide_eq_true_eq] at h
    simp only [inB, decide_eq_true_eq]
    omega

theorem isM2_group (i : ℕ) (x : T4Item k) (h : isM2 i x = true) : itemGroup x = i := by
  rcases x with u | ⟨g, p | q⟩
  · simp [isM2] at h
  · simp [isM2] at h
  · simp only [isM2, decide_eq_true_eq] at h
    simp only [itemGroup]
    omega

theorem beta_eq (X : FractionalAllocation (T4Agent k) (T4Item k)) (g : Fin (k - 1)) :
    betaShare k X (g.val + 1) =
      (∑ r : Fin ((2 ^ k) ^ (g.val + 1)),
        ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = g.val + 1),
          X.f a (Sum.inr ⟨g, Sum.inr r⟩)) / ((2 : ℝ) ^ k) ^ (g.val + 1) := by
  unfold betaShare
  congr 1
  rw [Finset.sum_comm, Finset.sum_filter, sum_items]
  simp only [isM2]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'
    have : ¬ (g'.val + 2 = g.val + 1 + 1) := by
      intro h; apply hg'; ext; omega
    have h2 : ¬ (g'.val = g.val) := fun h => hg' (Fin.ext h)
    simp [this, h2]
  · intro h; exact absurd (mem_univ _) h

section main

variable (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (X : FractionalAllocation (T4Agent k) (T4Item k)) (β : ℝ)
    (hβ : β < 2 - ϵ)
    (hX : ∀ a, fracCost (thm4Instance k) X a ≤ β * WMMS (thm4Instance k) a)
    (hobs1 : ∀ i, 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.inB (i + 1) x = true →
      ∀ a : T4Agent k, i < T4.agentGroup a → X.f a x = 0)
    (hobs2 : ∀ i, 1 ≤ i → i ≤ k - 1 →
      (∃ x : T4Item k, T4.isM2 (i + 1) x = true ∧
        ∃ a : T4Agent k, T4.agentGroup a = i + 1 ∧ 0 < X.f a x) →
      ∀ a' : T4Agent k, T4.agentGroup a' = i → ∀ x' : T4Item k, i + 1 < T4.itemGroup x' →
        X.f a' x' = 0)

include hobs1 hobs2 in
theorem C_lemma : ∀ q, 1 ≤ q → q + 1 ≤ k - 1 →
    (∀ r, 1 ≤ r → r ≤ q → betaShare k X r < 1) →
    ∀ a' : T4Agent k, agentGroup a' = q → ∀ x' : T4Item k, q + 1 < itemGroup x' →
      X.f a' x' = 0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q IH =>
  intro hq1 hqk hb a' ha' x' hx'
  apply hobs2 q hq1 (by omega) _ a' ha' x' hx'
  by_contra hne
  push Not at hne
  -- every item of M²_{q+1} is held entirely by G_q
  have hphi : ∀ x : T4Item k, isM2 (q + 1) x = true →
      ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = q), X.f a x = 1 := by
    intro x hx
    apply phi_eq_one
    intro a ha
    have hg1 : 1 ≤ agentGroup a := by unfold agentGroup; omega
    rcases lt_trichotomy (agentGroup a) q with h | h | h
    · apply IH (agentGroup a) h hg1 (by omega) (fun r hr1 hr2 => hb r hr1 (by omega)) a rfl x
      rw [isM2_group _ x hx]; omega
    · exact absurd h ha
    · by_cases h2 : agentGroup a = q + 1
      · exact le_antisymm (hne x hx a h2) (X.nonneg a x)
      · exact hobs1 (q + 1) (by omega) hqk x (isM2_inB _ x hx) a (by omega)
  have hbq := hb q hq1 le_rfl
  obtain ⟨g, rfl⟩ : ∃ g : Fin (k - 1), q = g.val + 1 := ⟨⟨q - 1, by omega⟩, by simp only; omega⟩
  rw [beta_eq X g] at hbq
  have hall : ∀ r : Fin ((2 ^ k) ^ (g.val + 1)),
      ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = g.val + 1),
        X.f a (Sum.inr ⟨g, Sum.inr r⟩) = 1 := by
    intro r
    apply hphi
    simp only [isM2, decide_eq_true_eq]
  rw [Finset.sum_congr rfl (fun r _ => hall r)] at hbq
  simp at hbq

include hϵ0 hϵ1 hk hβ hX hobs1 hobs2 in
theorem main : ∀ p, 1 ≤ p → p ≤ k - 1 → betaShare k X p < 1 := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p IH =>
  intro hp1 hpk
  by_contra hge
  push Not at hge
  have hk5 : (4 : ℝ) < k := by
    have : 4 < 4 / ϵ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨g, rfl⟩ : ∃ g : Fin (k - 1), p = g.val + 1 := ⟨⟨p - 1, by omega⟩, by simp only; omega⟩
  have hb' : (((2 : ℝ) ^ k) ^ (g.val + 1) : ℝ) ≤ 2 * (tSize k (g.val + 2) : ℝ) + 4 * ((2 : ℝ) ^ k) ^ g.val := by
    exact_mod_cast tSize_bound k hk2 g.val
  have hC := C_lemma X hobs1 hobs2
  set φ : T4Item k → ℝ := fun x =>
    ∑ a ∈ univ.filter (fun a : T4Agent k => agentGroup a = g.val + 1), X.f a x with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => sum_nonneg (fun a _ => X.nonneg a x)
  -- the items of T_{p+1} go entirely to G_p
  have hT : ∀ q : Fin ((2 ^ k) ^ (g.val + 1) / 2), q.val < tSize k (g.val + 2) →
      φ (Sum.inr ⟨g, Sum.inl q⟩) = 1 := by
    intro q hq
    apply phi_eq_one
    intro a ha
    have hg1 : 1 ≤ agentGroup a := by unfold agentGroup; omega
    rcases lt_or_gt_of_ne ha with h | h
    · exact hC (agentGroup a) hg1 (by omega)
        (fun r hr1 hr2 => IH r (by omega) hr1 (by omega)) a rfl _ (by simp only [itemGroup]; omega)
    · apply hobs1 (g.val + 1) (by omega) hpk _ _ a h
      have hq' : q.val < tSize k (g.val + 1 + 1) := hq
      simp [inB, hq']
  -- the item of M_1 goes to G_1
  have hM1 : g.val = 0 → φ (Sum.inl ()) = 1 := by
    intro h0
    apply phi_eq_one
    intro a ha
    have hg1 : 1 ≤ agentGroup a := by unfold agentGroup; omega
    apply hobs1 (g.val + 1) (by omega) hpk _ _ a (by omega)
    simp only [inB, decide_eq_true_eq]; omega
  set D : ℝ := (2 : ℝ) ^ k with hD
  have hD0 : 0 < D := by positivity
  set E : ℝ := D ^ g.val with hE
  have hE0 : 0 < E := by positivity
  set u : ℝ := (2 : ℝ) ^ g.val with hu
  have hu0 : 0 < u := by positivity
  set w2 := weight k (g.val + 2) with hw2
  have hw2e : w2 * (D * E) = u := by
    rw [hw2, weight_succ, hE, hu, hD, ← pow_succ']; field_simp
  -- lower bound pieces
  have hts : tSize k (g.val + 2) ≤ (2 ^ k) ^ (g.val + 1) / 2 := by
    unfold tSize
    rw [show g.val + 2 - 1 = g.val + 1 by omega]
    exact Nat.sub_le _ _
  set T : ℝ := (tSize k (g.val + 2) : ℝ) with hTdef
  have hA : T * w2 ≤ ∑ q : Fin ((2 ^ k) ^ (g.val + 1) / 2),
      cost k (g.val + 1) (Sum.inr ⟨g, Sum.inl q⟩) * φ (Sum.inr ⟨g, Sum.inl q⟩) := by
    rw [hTdef, ← sum_fin_lt _ _ hts]
    apply sum_le_sum
    intro q _
    have hc : cost k (g.val + 1) (Sum.inr ⟨g, Sum.inl q⟩) = w2 := by
      simp only [cost]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hc]
    split_ifs with hq
    · rw [hT q hq, mul_one]
    · exact mul_nonneg (weight_pos _ _).le (hφ0 _)
  set S : ℝ := ∑ r : Fin ((2 ^ k) ^ (g.val + 1)), φ (Sum.inr ⟨g, Sum.inr r⟩) with hS
  have hB : ∑ r : Fin ((2 ^ k) ^ (g.val + 1)),
      cost k (g.val + 1) (Sum.inr ⟨g, Sum.inr r⟩) * φ (Sum.inr ⟨g, Sum.inr r⟩) = w2 / 2 * S := by
    rw [hS, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    have hc : cost k (g.val + 1) (Sum.inr ⟨g, Sum.inr r⟩) = w2 / 2 := by
      simp only [cost]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hc]
  have hSge : D * E ≤ S := by
    have h1 := hge
    rw [beta_eq X g] at h1
    rw [le_div_iff₀ (by positivity), one_mul] at h1
    rw [hD, hE, ← pow_succ']
    exact h1
  have hFnn : ∀ x, 0 ≤ cost k (g.val + 1) x * φ x := fun x => mul_nonneg (cost_nonneg _ _ _) (hφ0 x)
  have hsplit := sum_items (fun x => cost k (g.val + 1) x * φ x)
  have hsingle := Finset.single_le_sum (f := fun g' : Fin (k - 1) =>
      (∑ p : Fin ((2 ^ k) ^ (g'.val + 1) / 2),
        cost k (g.val + 1) (Sum.inr ⟨g', Sum.inl p⟩) * φ (Sum.inr ⟨g', Sum.inl p⟩)) +
      ∑ q : Fin ((2 ^ k) ^ (g'.val + 1)),
        cost k (g.val + 1) (Sum.inr ⟨g', Sum.inr q⟩) * φ (Sum.inr ⟨g', Sum.inr q⟩))
    (fun g' _ => add_nonneg (sum_nonneg (fun _ _ => hFnn _)) (sum_nonneg (fun _ _ => hFnn _)))
    (mem_univ g)
  -- upper bound
  have hup : ∑ x, cost k (g.val + 1) x * φ x ≤ E * (β * weight k (g.val + 1)) := by
    have hgc := grp_const (k := k) (g.val + 1) (by omega) (by omega) (β * weight k (g.val + 1))
    rw [show g.val + 1 - 1 = g.val by omega] at hgc
    rw [hφ, ← grp_cost, hE, hD, ← hgc]
    apply sum_le_sum
    intro a ha
    simp only [mem_filter] at ha
    have h1 := hX a
    rw [lemma_2 ϵ hϵ0 hϵ1 k hk a] at h1
    have h2 : (thm4Instance k).w a = weight k (g.val + 1) := by
      show weight k (agentGroup a) = _; rw [ha.2]
    rw [h2] at h1; exact h1
  -- key inequality: β D ≥ 2 D − 4
  have hx : (D - 4) * u ≤ 2 * (T * w2) * D := by
    rw [pow_succ', ← hE] at hb'
    have : 2 * (T * w2) * D * E = 2 * T * u := by rw [← hw2e]; ring
    have h3 : (D - 4) * u * E ≤ 2 * (T * w2) * D * E := by rw [this]; nlinarith
    exact le_of_mul_le_mul_right h3 hE0
  have hy : u / 2 ≤ w2 / 2 * S := by
    have : w2 / 2 * (D * E) = u / 2 := by rw [← hw2e]; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hSge (by have := weight_pos k (g.val + 2); positivity)
  have hkey : 2 * D - 4 ≤ β * D := by
    rcases Nat.eq_zero_or_pos g.val with h0 | hpos
    · have hF1 : cost k (g.val + 1) (Sum.inl ()) * φ (Sum.inl ()) = 1 := by
        rw [hM1 h0, h0]; simp [cost]
      have hw1 : weight k (g.val + 1) = 1 := by rw [h0]; simp [weight]
      have hE1 : E = 1 := by rw [hE, h0, pow_zero]
      have hu1 : u = 1 := by rw [hu, h0, pow_zero]
      rw [hw1, hE1] at hup
      rw [hu1] at hx hy
      have : 1 + T * w2 + w2 / 2 * S ≤ β := by
        have := hsplit.symm.le.trans hup
        rw [hF1] at this
        linarith [hsingle, hA, hB]
      nlinarith
    · obtain ⟨g', hg'⟩ : ∃ g', g.val = g' + 1 := ⟨g.val - 1, by omega⟩
      have hw1 : E * weight k (g.val + 1) = u / 2 := by
        rw [hE, hu, hg', show g' + 1 + 1 = g' + 2 by ring, weight_succ, hD]
        field_simp; ring
      have hF0 := hFnn (Sum.inl ())
      have : T * w2 + w2 / 2 * S ≤ β * (u / 2) := by
        have := hsplit.symm.le.trans hup
        rw [← hw1]
        linarith [hsingle, hA, hB]
      have h4 : (2 * D - 4) * u ≤ β * D * u := by nlinarith
      exact le_of_mul_le_mul_right h4 hu0
  -- contradiction with 4 < ϵ D
  have hkD : (k : ℝ) < D := by
    rw [hD]; exact_mod_cast Nat.lt_two_pow_self
  have hεk : 4 < ϵ * k := by
    have h6 : 4 < ϵ ^ 2 * k := by
      have := mul_lt_mul_of_pos_left hk (by positivity : (0 : ℝ) < ϵ ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have : ϵ ^ 2 * k ≤ ϵ * k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
    linarith
  have hεD : 4 < ϵ * D := by
    have := mul_lt_mul_of_pos_left hkD hϵ0
    linarith
  have h7 : β * D < (2 - ϵ) * D := mul_lt_mul_of_pos_right hβ hD0
  linarith

end main

end C13

end ChoresWMMS

open ChoresWMMS

theorem solution (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (X : FractionalAllocation (T4Agent k) (T4Item k)) (β : ℝ)
    (hβ : β < 2 - ϵ)
    (hX : ∀ a, fracCost (thm4Instance k) X a ≤ β * WMMS (thm4Instance k) a)
    (hobs1 : ∀ i, 1 ≤ i → i ≤ k - 1 → ∀ x : T4Item k, T4.inB (i + 1) x = true →
      ∀ a : T4Agent k, i < T4.agentGroup a → X.f a x = 0)
    (hobs2 : ∀ i, 1 ≤ i → i ≤ k - 1 →
      (∃ x : T4Item k, T4.isM2 (i + 1) x = true ∧
        ∃ a : T4Agent k, T4.agentGroup a = i + 1 ∧ 0 < X.f a x) →
      ∀ a' : T4Agent k, T4.agentGroup a' = i → ∀ x' : T4Item k, i + 1 < T4.itemGroup x' →
        X.f a' x' = 0)
    (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    betaShare k X i < 1 :=
  C13.main ϵ hϵ0 hϵ1 hk X β hβ hX hobs1 hobs2 i hi1 hik
