-- Prove2me | solution 1 for CalendarDependentRM.lemma_B_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T16:02:45.031861+00:00
-- url     : https://prove2.me/submissions/6092a874-9d24-49a8-8dc5-2bd088471243

import Mathlib
import Definitions.hex_e3.hex_9f.Def_CalendarDependentRM_Instance_IsFeasible12
import Theorems.hex_b7.hex_55.Thm_CalendarDependentRM_lemma_B_2

open scoped Classical
open CalendarDependentRM

namespace LemmaB3Aux

section DemandChainMarkov

variable {K T : ℕ} (C : DemandChain K T)

lemma prev_congr {k : Fin K} {d₁ d₂ : Fin K → Fin T}
    (h : ∀ m : Fin K, m < k → d₁ m = d₂ m) : C.prev d₁ k = C.prev d₂ k := by
  unfold DemandChain.prev
  split_ifs with h0
  · rfl
  · exact h ⟨(k : ℕ) - 1, by omega⟩ (by show (k : ℕ) - 1 < (k : ℕ); omega)

noncomputable def truncProb (n : ℕ) (d : Fin K → Fin T) : ℝ :=
  (∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n), C.trans m (C.prev d m) (d m)) *
  (∏ m ∈ Finset.univ.filter (fun m : Fin K => n ≤ (m : ℕ)), if d m = C.D0 then 1 else 0)

lemma truncProb_K (d : Fin K → Fin T) : truncProb C K d = C.pathProb d := by
  unfold truncProb DemandChain.pathProb
  have h1 : Finset.univ.filter (fun m : Fin K => (m : ℕ) < K) = Finset.univ :=
    Finset.filter_true_of_mem (fun m _ => m.isLt)
  have h2 : Finset.univ.filter (fun m : Fin K => K ≤ (m : ℕ)) = ∅ :=
    Finset.filter_false_of_mem (fun m _ => not_le.mpr m.isLt)
  rw [h1, h2, Finset.prod_empty, mul_one]

lemma sum_truncProb_step (n : ℕ) (hn : n < K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < n → d₁ m = d₂ m) → f d₁ = f d₂)
    (g : Fin T → Fin T → ℝ) :
    ∑ d, f d * g (C.prev d ⟨n, hn⟩) (d ⟨n, hn⟩) * truncProb C (n + 1) d =
    ∑ d, f d * (∑ x, g (C.prev d ⟨n, hn⟩) x * C.trans ⟨n, hn⟩ (C.prev d ⟨n, hn⟩) x) *
      truncProb C n d := by
  let m₀ : Fin K := ⟨n, hn⟩
  have hsplit := @Fintype.sum_equiv _ _ ℝ _ _ _ (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T))
  rw [hsplit _ (fun p =>
      let d := (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T)).symm p
      f d * g (C.prev d m₀) (d m₀) * truncProb C (n + 1) d)
      (fun d => by dsimp only; rw [Equiv.symm_apply_apply])]
  rw [hsplit _ (fun p =>
      let d := (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T)).symm p
      f d * (∑ x, g (C.prev d m₀) x * C.trans m₀ (C.prev d m₀) x) * truncProb C n d)
      (fun d => by dsimp only; rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d' _ => ?_
  let mk : Fin T → (Fin K → Fin T) := fun x =>
    (Equiv.piSplitAt m₀ (fun _ : Fin K => Fin T)).symm (x, d')
  have hmk_eq : ∀ x, mk x m₀ = x := fun x => by
    simp [mk, Equiv.piSplitAt_symm_apply]
  have hmk_ne : ∀ x (m : Fin K) (hm : m ≠ m₀), mk x m = d' ⟨m, hm⟩ := fun x m hm => by
    simp [mk, Equiv.piSplitAt_symm_apply, hm]
  have hf_const : ∀ x, f (mk x) = f (mk C.D0) := fun x =>
    hf _ _ (fun m hm => by
      have hne : m ≠ m₀ := fun h => by have := congrArg Fin.val h; dsimp [m₀] at this; omega
      rw [hmk_ne x m hne, hmk_ne C.D0 m hne])
  have hprev_const : ∀ x, C.prev (mk x) m₀ = C.prev (mk C.D0) m₀ := fun x =>
    prev_congr C (fun m hm => by
      have hne : m ≠ m₀ := ne_of_lt hm
      rw [hmk_ne x m hne, hmk_ne C.D0 m hne])
  have hS1 : Finset.univ.filter (fun m : Fin K => (m : ℕ) < n + 1) =
      insert m₀ (Finset.univ.filter (fun m : Fin K => (m : ℕ) < n)) := by
    ext m; simp [m₀, Fin.ext_iff]; omega
  have hS1_not : m₀ ∉ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n) := by
    simp [m₀]
  have hS2 : Finset.univ.filter (fun m : Fin K => n ≤ (m : ℕ)) =
      insert m₀ (Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ))) := by
    ext m; simp [m₀, Fin.ext_iff]; omega
  have hS2_not : m₀ ∉ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)) := by
    simp [m₀]
  have hP1 : ∀ x,
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n),
        C.trans m (C.prev (mk x) m) (mk x m) =
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n),
        C.trans m (C.prev (mk C.D0) m) (mk C.D0 m) := fun x => by
    refine Finset.prod_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hne : m ≠ m₀ := fun h => by have := congrArg Fin.val h; dsimp [m₀] at this; omega
    rw [hmk_ne x m hne, hmk_ne C.D0 m hne]
    congr 1
    exact prev_congr C (fun m' hm' => by
      have hne' : m' ≠ m₀ := fun h => by
        have h1 := congrArg Fin.val h; dsimp [m₀] at h1
        have h2 : (m' : ℕ) < (m : ℕ) := hm'
        omega
      rw [hmk_ne x m' hne', hmk_ne C.D0 m' hne'])
  have hP2 : ∀ x,
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)),
        (if mk x m = C.D0 then (1 : ℝ) else 0) =
      ∏ m ∈ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)),
        (if mk C.D0 m = C.D0 then (1 : ℝ) else 0) := fun x => by
    refine Finset.prod_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hne : m ≠ m₀ := fun h => by have := congrArg Fin.val h; dsimp [m₀] at this; omega
    rw [hmk_ne x m hne, hmk_ne C.D0 m hne]
  let P1 := ∏ m ∈ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n),
    C.trans m (C.prev (mk C.D0) m) (mk C.D0 m)
  let P2 := ∏ m ∈ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)),
    (if mk C.D0 m = C.D0 then (1 : ℝ) else 0)
  have hLHS : ∀ x, f (mk x) * g (C.prev (mk x) m₀) (mk x m₀) * truncProb C (n + 1) (mk x) =
      (f (mk C.D0) * P1 * P2) * (g (C.prev (mk C.D0) m₀) x * C.trans m₀ (C.prev (mk C.D0) m₀) x) := by
    intro x
    unfold truncProb
    rw [hS1, Finset.prod_insert hS1_not, hP1 x, hP2 x, hf_const x, hprev_const x, hmk_eq x]
    ring
  have hRHS : ∀ x,
      f (mk x) * (∑ y, g (C.prev (mk x) m₀) y * C.trans m₀ (C.prev (mk x) m₀) y) *
        truncProb C n (mk x) =
      (if x = C.D0 then (1 : ℝ) else 0) *
        ((f (mk C.D0) * P1 * P2) *
          (∑ y, g (C.prev (mk C.D0) m₀) y * C.trans m₀ (C.prev (mk C.D0) m₀) y)) := by
    intro x
    unfold truncProb
    rw [hS2, Finset.prod_insert hS2_not, hP1 x, hP2 x, hf_const x, hprev_const x, hmk_eq x]
    ring
  change ∑ x, f (mk x) * g (C.prev (mk x) m₀) (mk x m₀) * truncProb C (n + 1) (mk x) =
      ∑ x, f (mk x) * (∑ y, g (C.prev (mk x) m₀) y * C.trans m₀ (C.prev (mk x) m₀) y) *
        truncProb C n (mk x)
  simp_rw [hLHS, hRHS, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 : ∑ x : Fin T, (if x = C.D0 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single C.D0]
    · rw [if_pos rfl]
    · intro x _ hx; rw [if_neg hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, one_mul]

lemma sum_truncProb_const (n : ℕ) (hn : n < K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < n → d₁ m = d₂ m) → f d₁ = f d₂) :
    ∑ d, f d * truncProb C (n + 1) d = ∑ d, f d * truncProb C n d := by
  have h := sum_truncProb_step C n hn hf (fun _ _ => 1)
  simp only [mul_one, one_mul, C.trans_sum] at h
  exact h

lemma sum_truncProb_eq_pathProb (n : ℕ) (hn : n ≤ K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < n → d₁ m = d₂ m) → f d₁ = f d₂) :
    ∑ d, f d * C.pathProb d = ∑ d, f d * truncProb C n d := by
  have key : ∀ m, n ≤ m → m ≤ K → ∑ d, f d * truncProb C m d = ∑ d, f d * truncProb C n d := by
    intro m hnm hmK
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ m ih =>
      by_cases hnm' : n ≤ m
      · rw [sum_truncProb_const C m (by omega) (fun d₁ d₂ h => hf d₁ d₂ (fun r hr => h r (by omega)))]
        exact ih hnm' (by omega)
      · have : m + 1 = n := by omega
        rw [this]
  calc ∑ d, f d * C.pathProb d
      = ∑ d, f d * truncProb C K d := by simp_rw [truncProb_K]
    _ = ∑ d, f d * truncProb C n d := key K hn le_rfl

lemma sum_pathProb_stage (k : Fin K)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → f d₁ = f d₂)
    (g : Fin T → Fin T → ℝ) :
    ∑ d, f d * g (C.prev d k) (d k) * C.pathProb d =
    ∑ d, f d * (∑ x, g (C.prev d k) x * C.trans k (C.prev d k) x) * C.pathProb d := by
  have h1 : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < (k : ℕ) + 1 → d₁ m = d₂ m) →
      f d₁ * g (C.prev d₁ k) (d₁ k) = f d₂ * g (C.prev d₂ k) (d₂ k) := by
    intro d₁ d₂ h
    rw [hf d₁ d₂ (fun m hm => h m (by omega)),
      prev_congr C (fun m hm => h m (by omega)), h k (by omega)]
  have h2 : ∀ d₁ d₂, (∀ m : Fin K, (m : ℕ) < (k : ℕ) → d₁ m = d₂ m) →
      f d₁ * (∑ x, g (C.prev d₁ k) x * C.trans k (C.prev d₁ k) x) =
      f d₂ * (∑ x, g (C.prev d₂ k) x * C.trans k (C.prev d₂ k) x) := by
    intro d₁ d₂ h
    rw [hf d₁ d₂ (fun m hm => h m hm), prev_congr C (fun m hm => h m hm)]
  rw [sum_truncProb_eq_pathProb C ((k : ℕ) + 1) k.isLt h1]
  rw [sum_truncProb_step C (k : ℕ) k.isLt (fun d₁ d₂ h => hf d₁ d₂ (fun m hm => h m hm)) g]
  rw [← sum_truncProb_eq_pathProb C (k : ℕ) (Nat.le_of_lt k.isLt) h2]

lemma prob_and_stage (k : Fin K) (q : Fin T)
    {A : (Fin K → Fin T) → Prop}
    (hA : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → (A d₁ ↔ A d₂))
    (B : Fin T → Prop) :
    C.prob (fun d => A d ∧ C.prev d k = q ∧ B (d k)) =
    C.prob (fun d => A d ∧ C.prev d k = q) * ∑ p : Fin T, if B p then C.trans k q p else 0 := by
  let f : (Fin K → Fin T) → ℝ := fun d => if A d ∧ C.prev d k = q then 1 else 0
  let g : Fin T → Fin T → ℝ := fun _ x => if B x then 1 else 0
  have hf : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → f d₁ = f d₂ := by
    intro d₁ d₂ h
    simp only [f, hA d₁ d₂ h, prev_congr C h]
  have hstep := sum_pathProb_stage C k hf g
  have hL : C.prob (fun d => A d ∧ C.prev d k = q ∧ B (d k)) =
      ∑ d, f d * g (C.prev d k) (d k) * C.pathProb d := by
    unfold DemandChain.prob
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f, g]
    by_cases h1 : A d ∧ C.prev d k = q <;> by_cases h2 : B (d k) <;> simp [h1, h2]
  have hR : ∑ d, f d * (∑ x, g (C.prev d k) x * C.trans k (C.prev d k) x) * C.pathProb d =
      C.prob (fun d => A d ∧ C.prev d k = q) * ∑ p : Fin T, if B p then C.trans k q p else 0 := by
    unfold DemandChain.prob
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f, g]
    split_ifs with h1
    · rw [h1.2, one_mul]
      have hsum : ∑ x : Fin T, (if B x then (1 : ℝ) else 0) * C.trans k q x =
          ∑ p : Fin T, if B p then C.trans k q p else 0 := by
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hsum]; ring
    · ring
  rw [hL, hstep, hR]

lemma prob_and_stage_ge (k : Fin K) (q t : Fin T)
    {A : (Fin K → Fin T) → Prop}
    (hA : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → (A d₁ ↔ A d₂)) :
    C.prob (fun d => A d ∧ C.prev d k = q ∧ t ≤ d k) =
    C.prob (fun d => A d ∧ C.prev d k = q) * C.tail k q (t : ℕ) := by
  rw [prob_and_stage C k q hA (fun p => t ≤ p)]
  congr 1
  unfold DemandChain.tail
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : (t : ℕ) ≤ (p : ℕ)
  · rw [if_pos (Fin.le_def.mpr h), if_pos h]
  · have h' : ¬ t ≤ p := fun hle => h (Fin.le_def.mp hle)
    rw [if_neg h', if_neg h]

lemma prob_and_stage_eq (k : Fin K) (q r : Fin T)
    {A : (Fin K → Fin T) → Prop}
    (hA : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → (A d₁ ↔ A d₂)) :
    C.prob (fun d => A d ∧ C.prev d k = q ∧ d k = r) =
    C.prob (fun d => A d ∧ C.prev d k = q) * C.trans k q r := by
  rw [prob_and_stage C k q hA (fun p => p = r)]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathProb_nonneg (d : Fin K → Fin T) : 0 ≤ C.pathProb d :=
  Finset.prod_nonneg fun m _ => C.trans_nonneg m _ _

lemma prob_nonneg (E : (Fin K → Fin T) → Prop) : 0 ≤ C.prob E :=
  Finset.sum_nonneg fun d _ => by split_ifs <;> [exact pathProb_nonneg C d; exact le_rfl]

lemma prob_congr {E₁ E₂ : (Fin K → Fin T) → Prop} (h : ∀ d, E₁ d ↔ E₂ d) :
    C.prob E₁ = C.prob E₂ := by
  unfold DemandChain.prob
  refine Finset.sum_congr rfl fun d _ => by simp [h d]

lemma tail_nonneg (k : Fin K) (q : Fin T) (t : ℕ) : 0 ≤ C.tail k q t :=
  Finset.sum_nonneg fun p _ => C.trans_nonneg k q p

lemma tail_zero (k : Fin K) (q : Fin T) : C.tail k q 0 = 1 := by
  unfold DemandChain.tail
  have h : Finset.univ.filter (fun p : Fin T => 0 ≤ (p : ℕ)) = Finset.univ :=
    Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)
  rw [h, C.trans_sum]

lemma tail_succ_add (k : Fin K) (q : Fin T) (t : Fin T) :
    C.trans k q t + C.tail k q ((t : ℕ) + 1) = C.tail k q (t : ℕ) := by
  unfold DemandChain.tail
  have h : Finset.univ.filter (fun p : Fin T => (t : ℕ) ≤ (p : ℕ)) =
      insert t (Finset.univ.filter (fun p : Fin T => (t : ℕ) + 1 ≤ (p : ℕ))) := by
    ext p; simp [Fin.ext_iff]; omega
  have hnot : t ∉ Finset.univ.filter (fun p : Fin T => (t : ℕ) + 1 ≤ (p : ℕ)) := by simp
  rw [h, Finset.sum_insert hnot]

lemma tail_succ_le (k : Fin K) (q : Fin T) (t : ℕ) : C.tail k q (t + 1) ≤ C.tail k q t := by
  unfold DemandChain.tail
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => C.trans_nonneg k q p)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

lemma theta_mul_tail (k : Fin K) (t : ℕ) (q : Fin T) :
    C.theta k t q * C.tail k q t = C.tail k q (t + 1) := by
  unfold DemandChain.theta
  by_cases h : C.tail k q t = 0
  · have hle := tail_succ_le C k q t
    have hnn := tail_nonneg C k q (t + 1)
    have h0 : C.tail k q (t + 1) = 0 := le_antisymm (h ▸ hle) hnn
    simp [h, h0]
  · exact div_mul_cancel₀ _ h

lemma one_sub_theta_mul_tail (k : Fin K) (t q : Fin T) :
    (1 - C.theta k (t : ℕ) q) * C.tail k q (t : ℕ) = C.trans k q t := by
  have h1 := theta_mul_tail C k (t : ℕ) q
  have h2 := tail_succ_add C k q t
  linarith

lemma prob_reach_eq (k : Fin K) (t q : Fin T) :
    C.prob (C.reach k t q) = C.prob (fun d => C.prev d k = q) * C.tail k q (t : ℕ) := by
  have h := prob_and_stage_ge C k q t (A := fun _ => True) (fun _ _ _ => Iff.rfl)
  have hL : C.prob (C.reach k t q) = C.prob (fun d => True ∧ C.prev d k = q ∧ t ≤ d k) :=
    prob_congr C fun d => by unfold DemandChain.reach; tauto
  have hR1 : C.prob (fun d => True ∧ C.prev d k = q) = C.prob (fun d => C.prev d k = q) :=
    prob_congr C fun d => by simp
  rw [hL, h, hR1]

lemma reach_depends_prefix {ℓ k : Fin K} (hℓk : ℓ < k) (s p : Fin T) :
    ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) →
      (C.reach ℓ s p d₁ ↔ C.reach ℓ s p d₂) := by
  intro d₁ d₂ h
  unfold DemandChain.reach
  rw [h ℓ hℓk, prev_congr C (fun m hm => h m (lt_trans hm hℓk))]

lemma prob_reach_and_earlier {ℓ k : Fin K} (hℓk : ℓ < k) (t q s p : Fin T) :
    C.prob (fun d => C.reach k t q d ∧ C.reach ℓ s p d) =
    C.prob (fun d => C.reach ℓ s p d ∧ C.prev d k = q) * C.tail k q (t : ℕ) := by
  have h := prob_and_stage_ge C k q t (reach_depends_prefix C hℓk s p)
  have hL : C.prob (fun d => C.reach k t q d ∧ C.reach ℓ s p d) =
      C.prob (fun d => C.reach ℓ s p d ∧ C.prev d k = q ∧ t ≤ d k) :=
    prob_congr C fun d => by unfold DemandChain.reach; tauto
  rw [hL, h]

lemma theta_mul_prob_reach (k : Fin K) (q : Fin T) (t : ℕ) (ht : t + 1 < T) :
    C.theta k t q * C.prob (C.reach k ⟨t, by omega⟩ q) = C.prob (C.reach k ⟨t + 1, ht⟩ q) := by
  rw [prob_reach_eq, prob_reach_eq]
  calc C.theta k t q * (C.prob (fun d => C.prev d k = q) * C.tail k q t)
      = C.prob (fun d => C.prev d k = q) * (C.theta k t q * C.tail k q t) := by ring
    _ = C.prob (fun d => C.prev d k = q) * C.tail k q (t + 1) := by rw [theta_mul_tail]

lemma theta_mul_condProb_earlier {ℓ k : Fin K} (hℓk : ℓ < k) (q s p : Fin T) (t : ℕ)
    (ht : t + 1 < T) :
    C.theta k t q * C.condProb (C.reach k ⟨t, by omega⟩ q) (C.reach ℓ s p) =
    C.condProb (C.reach k ⟨t + 1, ht⟩ q) (C.reach ℓ s p) := by
  unfold DemandChain.condProb
  rw [prob_reach_and_earlier C hℓk, prob_reach_and_earlier C hℓk]
  rw [mul_div_assoc']
  congr 1
  calc C.theta k t q * (C.prob (fun d => C.reach ℓ s p d ∧ C.prev d k = q) * C.tail k q t)
      = C.prob (fun d => C.reach ℓ s p d ∧ C.prev d k = q) * (C.theta k t q * C.tail k q t) := by
          ring
    _ = C.prob (fun d => C.reach ℓ s p d ∧ C.prev d k = q) * C.tail k q (t + 1) := by
          rw [theta_mul_tail]

lemma condProb_same_stage_num (k : Fin K) (q s t : Fin T) (hst : s ≤ t) :
    C.prob (fun d => t ≤ d k ∧ C.reach k s q d) = C.prob (C.reach k t q) :=
  prob_congr C fun d => by
    unfold DemandChain.reach
    constructor
    · rintro ⟨ht, _, hq⟩; exact ⟨ht, hq⟩
    · rintro ⟨ht, hq⟩; exact ⟨ht, le_trans hst ht, hq⟩

lemma theta_mul_condProb_same (k : Fin K) (q s : Fin T) (t : ℕ) (ht : t + 1 < T)
    (hst : s ≤ ⟨t, by omega⟩) :
    C.theta k t q * C.condProb (fun d => (⟨t, by omega⟩ : Fin T) ≤ d k) (C.reach k s q) =
    C.condProb (fun d => (⟨t + 1, ht⟩ : Fin T) ≤ d k) (C.reach k s q) := by
  unfold DemandChain.condProb
  have hst' : s ≤ ⟨t + 1, ht⟩ :=
    le_trans hst (Fin.mk_le_mk.mpr (Nat.le_succ t))
  rw [condProb_same_stage_num C k q s ⟨t, by omega⟩ hst,
      condProb_same_stage_num C k q s ⟨t + 1, ht⟩ hst']
  rw [mul_div_assoc', theta_mul_prob_reach]

lemma sum_one_sub_theta_prob_reach (k : ℕ) (hk : k + 1 < K) (q : Fin T) :
    ∑ p, (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) * C.prob (C.reach ⟨k, by omega⟩ q p) =
    C.prob (C.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) := by
  have hterm : ∀ p, (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) * C.prob (C.reach ⟨k, by omega⟩ q p) =
      C.prob (fun d => C.prev d ⟨k, by omega⟩ = p ∧ d ⟨k, by omega⟩ = q) := by
    intro p
    rw [prob_reach_eq]
    have h1 : (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) *
        (C.prob (fun d => C.prev d ⟨k, by omega⟩ = p) * C.tail ⟨k, by omega⟩ p (q : ℕ)) =
        C.prob (fun d => C.prev d ⟨k, by omega⟩ = p) * C.trans ⟨k, by omega⟩ p q := by
      rw [← one_sub_theta_mul_tail C ⟨k, by omega⟩ q p]; ring
    rw [h1]
    have h2 := prob_and_stage_eq C ⟨k, by omega⟩ p q (A := fun _ => True)
      (fun _ _ _ => Iff.rfl)
    have hL : C.prob (fun d => True ∧ C.prev d ⟨k, by omega⟩ = p ∧ d ⟨k, by omega⟩ = q) =
        C.prob (fun d => C.prev d ⟨k, by omega⟩ = p ∧ d ⟨k, by omega⟩ = q) :=
      prob_congr C fun d => by simp
    have hR1 : C.prob (fun d => True ∧ C.prev d ⟨k, by omega⟩ = p) =
        C.prob (fun d => C.prev d ⟨k, by omega⟩ = p) := prob_congr C fun d => by simp
    rw [hL, hR1] at h2
    exact h2.symm
  simp_rw [hterm]
  unfold DemandChain.prob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprev : C.prev d ⟨k + 1, hk⟩ = d ⟨k, by omega⟩ := by
    unfold DemandChain.prev; simp
  have hreach : C.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q d ↔ d ⟨k, by omega⟩ = q := by
    unfold DemandChain.reach
    rw [hprev]
    exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩
  by_cases hd : d ⟨k, by omega⟩ = q
  · rw [if_pos (hreach.mpr hd)]
    rw [Finset.sum_eq_single (C.prev d ⟨k, by omega⟩)]
    · simp [hd]
    · intro p _ hp; simp [hp.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (mt hreach.mp hd)]
    exact Finset.sum_eq_zero fun p _ => by simp [hd]

lemma sum_one_sub_theta_condProb_earlier (k : ℕ) (hk : k + 1 < K) (q : Fin T)
    {ℓ : Fin K} (hℓk : ℓ < ⟨k, by omega⟩) (s r : Fin T) :
    ∑ p, (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) *
        C.condProb (C.reach ⟨k, by omega⟩ q p) (C.reach ℓ s r) =
    C.condProb (C.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) (C.reach ℓ s r) := by
  unfold DemandChain.condProb
  simp_rw [mul_div_assoc']
  rw [← Finset.sum_div]
  congr 1
  have hterm : ∀ p, (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) *
        C.prob (fun d => C.reach ⟨k, by omega⟩ q p d ∧ C.reach ℓ s r d) =
      C.prob (fun d => C.reach ℓ s r d ∧ C.prev d ⟨k, by omega⟩ = p ∧ d ⟨k, by omega⟩ = q) := by
    intro p
    rw [prob_reach_and_earlier C hℓk]
    have h1 : (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) *
        (C.prob (fun d => C.reach ℓ s r d ∧ C.prev d ⟨k, by omega⟩ = p) *
          C.tail ⟨k, by omega⟩ p (q : ℕ)) =
        C.prob (fun d => C.reach ℓ s r d ∧ C.prev d ⟨k, by omega⟩ = p) *
          C.trans ⟨k, by omega⟩ p q := by
      rw [← one_sub_theta_mul_tail C ⟨k, by omega⟩ q p]; ring
    rw [h1]
    have h2 := prob_and_stage_eq C ⟨k, by omega⟩ p q (reach_depends_prefix C hℓk s r)
    exact h2.symm
  simp_rw [hterm]
  unfold DemandChain.prob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hprev : C.prev d ⟨k + 1, hk⟩ = d ⟨k, by omega⟩ := by
    unfold DemandChain.prev; simp
  have hreach : C.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q d ↔ d ⟨k, by omega⟩ = q := by
    unfold DemandChain.reach
    rw [hprev]
    exact ⟨fun h => h.2, fun h => ⟨Nat.zero_le _, h⟩⟩
  by_cases hd : d ⟨k, by omega⟩ = q ∧ C.reach ℓ s r d
  · rw [if_pos ⟨hreach.mpr hd.1, hd.2⟩]
    rw [Finset.sum_eq_single (C.prev d ⟨k, by omega⟩)]
    · simp [hd.1, hd.2]
    · intro p _ hp; simp [hp.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (fun h => hd ⟨hreach.mp h.1, h.2⟩)]
    exact Finset.sum_eq_zero fun p _ => by
      split_ifs with h
      · exact absurd ⟨h.2.2, h.1⟩ hd
      · rfl

lemma one_sub_theta_condProb_same (k : ℕ) (hk : k + 1 < K) (q p s : Fin T) (hsq : s ≤ q) :
    (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) *
      C.condProb (fun d => q ≤ d ⟨k, by omega⟩) (C.reach ⟨k, by omega⟩ s p) =
    C.condProb (C.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) (C.reach ⟨k, by omega⟩ s p) := by
  unfold DemandChain.condProb
  rw [mul_div_assoc', condProb_same_stage_num C ⟨k, by omega⟩ p s q hsq]
  congr 1
  rw [prob_reach_eq]
  have h1 : (1 - C.theta ⟨k, by omega⟩ (q : ℕ) p) *
      (C.prob (fun d => C.prev d ⟨k, by omega⟩ = p) * C.tail ⟨k, by omega⟩ p (q : ℕ)) =
      C.prob (fun d => C.prev d ⟨k, by omega⟩ = p) * C.trans ⟨k, by omega⟩ p q := by
    rw [← one_sub_theta_mul_tail C ⟨k, by omega⟩ q p]; ring
  rw [h1]
  have h2 := prob_and_stage_eq C ⟨k, by omega⟩ p q (A := fun _ => True)
    (fun _ _ _ => Iff.rfl)
  have hR1 : C.prob (fun d => True ∧ C.prev d ⟨k, by omega⟩ = p) =
      C.prob (fun d => C.prev d ⟨k, by omega⟩ = p) := prob_congr C fun d => by simp
  rw [hR1] at h2
  rw [← h2]
  refine prob_congr C fun d => ?_
  have hprev : C.prev d ⟨k + 1, hk⟩ = d ⟨k, by omega⟩ := by
    unfold DemandChain.prev; simp
  unfold DemandChain.reach
  rw [hprev]
  constructor
  · rintro ⟨_, hp, hq⟩
    exact ⟨⟨Nat.zero_le _, hq⟩, hq ▸ hsq, hp⟩
  · rintro ⟨⟨_, hq⟩, _, hp⟩
    exact ⟨trivial, hp, hq⟩

lemma condProb_next_of_gt (k : ℕ) (hk : k + 1 < K) (q p s : Fin T) (hqs : ¬ s ≤ q) :
    C.condProb (C.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) (C.reach ⟨k, by omega⟩ s p) = 0 := by
  unfold DemandChain.condProb
  have h0 : C.prob (fun d => C.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q d ∧ C.reach ⟨k, by omega⟩ s p d) = 0 := by
    unfold DemandChain.prob
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg]
    rintro ⟨⟨_, hprev⟩, hsd, _⟩
    have hp : C.prev d ⟨k + 1, hk⟩ = d ⟨k, by omega⟩ := by unfold DemandChain.prev; simp
    rw [hp] at hprev
    rw [hprev] at hsd
    exact hqs hsd
  rw [h0, zero_div]

lemma prob_reach_zero_init (h0 : 0 < K) (q : Fin T) :
    C.prob (C.reach ⟨0, h0⟩ ⟨0, q.pos⟩ q) = if C.D0 = q then 1 else 0 := by
  rw [prob_reach_eq, tail_zero, mul_one]
  have hprev : ∀ d, C.prev d ⟨0, h0⟩ = C.D0 := fun d => by unfold DemandChain.prev; simp
  simp_rw [hprev]
  by_cases h : C.D0 = q
  · rw [if_pos h]
    have h1 : C.prob (fun _ => C.D0 = q) = ∑ d, (1 : ℝ) * C.pathProb d := by
      unfold DemandChain.prob; simp [h]
    rw [h1, sum_truncProb_eq_pathProb C 0 (Nat.zero_le K) (fun _ _ _ => rfl)]
    simp only [one_mul, truncProb]
    have h0f : Finset.univ.filter (fun m : Fin K => (m : ℕ) < 0) = ∅ := by simp
    have hge : Finset.univ.filter (fun m : Fin K => 0 ≤ (m : ℕ)) = Finset.univ :=
      Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _)
    simp_rw [h0f, Finset.prod_empty, one_mul, hge]
    rw [Finset.sum_eq_single (fun _ => C.D0)]
    · simp
    · intro d _ hd
      have ⟨m, hm⟩ : ∃ m, d m ≠ C.D0 := by
        by_contra hall; push Not at hall; exact hd (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
    · intro hc; exact absurd (Finset.mem_univ _) hc
  · rw [if_neg h]
    unfold DemandChain.prob
    simp [h]

end DemandChainMarkov

section LemmaB3Proof

lemma condProb_self_mul_u {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
    {y : Fin K → R → Fin T → Fin T → ℝ} {u : Fin K → J → Fin T → Fin T → ℝ}
    {w : Fin K → Fin T → Fin T → ℝ} (h : I.IsFeasible12 y u w)
    (k : Fin K) (j : J) (t q : Fin T) :
    I.chain.condProb (fun d => t ≤ d k) (I.chain.reach k t q) * u k j t q = u k j t q := by
  by_cases hp : I.chain.prob (I.chain.reach k t q) = 0
  · have hw : w k t q = 0 := by
      rw [CalendarDependentRM.lemma_B_2 I.chain h.mem_W k t q, hp]
    have hu0 : u k j t q = 0 := by
      have h1 := h.u_nonneg k j t q
      have h2 := h.u_le k j t q
      rw [hw, mul_zero] at h2
      linarith
    simp [hu0]
  · unfold DemandChain.condProb
    rw [condProb_same_stage_num I.chain k q t t le_rfl, div_self hp, one_mul]

lemma lemma_B_3_aux {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
    {y : Fin K → R → Fin T → Fin T → ℝ} {u : Fin K → J → Fin T → Fin T → ℝ}
    {w : Fin K → Fin T → Fin T → ℝ} (h : I.IsFeasible12 y u w) (i : R) :
    ∀ (k : ℕ) (hk : k < K) (t : ℕ) (ht : t < T) (q : Fin T),
      I.chain.prob (I.chain.reach ⟨k, hk⟩ ⟨t, ht⟩ q) * (I.c i : ℝ) -
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k, hk⟩), ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (I.chain.reach ⟨k, hk⟩ ⟨t, ht⟩ q) (I.chain.reach ℓ s p) *
              u ℓ j s p) -
          ∑ s ∈ Finset.Iic (⟨t, ht⟩ : Fin T), ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (fun d => (⟨t, ht⟩ : Fin T) ≤ d ⟨k, hk⟩)
                (I.chain.reach ⟨k, hk⟩ s q) * u ⟨k, hk⟩ j s q =
        y ⟨k, hk⟩ i ⟨t, ht⟩ q := by
  intro k
  induction k with
  | zero =>
    intro hk t
    induction t with
    | zero =>
      intro ht q
      have hfilt : Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨0, hk⟩) = ∅ := by
        ext ℓ; simp [Fin.lt_def]
      have hIic : Finset.Iic (⟨0, ht⟩ : Fin T) = {⟨0, ht⟩} := by
        ext s; simp [Fin.le_def, Fin.ext_iff]
      rw [hfilt, Finset.sum_empty, sub_zero, hIic, Finset.sum_singleton]
      have hinit := h.init i hk q
      have hq0 : (⟨0, ht⟩ : Fin T) = ⟨0, q.pos⟩ := rfl
      rw [hq0, prob_reach_zero_init I.chain hk q]
      have hsu : ∑ j, (I.a i j : ℝ) *
          I.chain.condProb (fun d => (⟨0, q.pos⟩ : Fin T) ≤ d ⟨0, hk⟩)
            (I.chain.reach ⟨0, hk⟩ ⟨0, q.pos⟩ q) * u ⟨0, hk⟩ j ⟨0, q.pos⟩ q =
          ∑ j, (I.a i j : ℝ) * u ⟨0, hk⟩ j ⟨0, q.pos⟩ q := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, condProb_self_mul_u I h ⟨0, hk⟩ j ⟨0, q.pos⟩ q]
      rw [hsu]
      linarith
    | succ t iht =>
      intro ht q
      have ht' : t < T := by omega
      have hper := h.period i ⟨0, hk⟩ q t ht
      have hih := iht ht' q
      have hfilt : Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨0, hk⟩) = ∅ := by
        ext ℓ; simp [Fin.lt_def]
      rw [hfilt, Finset.sum_empty, sub_zero] at hih ⊢
      have hIic : Finset.Iic (⟨t + 1, ht⟩ : Fin T) =
          insert ⟨t + 1, ht⟩ (Finset.Iic (⟨t, ht'⟩ : Fin T)) := by
        ext s; simp [Fin.le_def, Fin.ext_iff]; omega
      have hnot : (⟨t + 1, ht⟩ : Fin T) ∉ Finset.Iic (⟨t, ht'⟩ : Fin T) := by
        simp [Fin.le_def]
      rw [hIic, Finset.sum_insert hnot]
      have hhead : ∑ j, (I.a i j : ℝ) *
          I.chain.condProb (fun d => (⟨t + 1, ht⟩ : Fin T) ≤ d ⟨0, hk⟩)
            (I.chain.reach ⟨0, hk⟩ ⟨t + 1, ht⟩ q) * u ⟨0, hk⟩ j ⟨t + 1, ht⟩ q =
          ∑ j, (I.a i j : ℝ) * u ⟨0, hk⟩ j ⟨t + 1, ht⟩ q := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, condProb_self_mul_u I h ⟨0, hk⟩ j ⟨t + 1, ht⟩ q]
      rw [hhead]
      have hstep_sum :
          I.chain.theta ⟨0, hk⟩ t q *
            ∑ s ∈ Finset.Iic (⟨t, ht'⟩ : Fin T), ∑ j,
              (I.a i j : ℝ) *
                I.chain.condProb (fun d => (⟨t, ht'⟩ : Fin T) ≤ d ⟨0, hk⟩)
                  (I.chain.reach ⟨0, hk⟩ s q) * u ⟨0, hk⟩ j s q =
          ∑ s ∈ Finset.Iic (⟨t, ht'⟩ : Fin T), ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (fun d => (⟨t + 1, ht⟩ : Fin T) ≤ d ⟨0, hk⟩)
                (I.chain.reach ⟨0, hk⟩ s q) * u ⟨0, hk⟩ j s q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hst : s ≤ ⟨t, ht'⟩ := Finset.mem_Iic.mp hs
        rw [← theta_mul_condProb_same I.chain ⟨0, hk⟩ q s t ht hst]
        ring
      have hprob := theta_mul_prob_reach I.chain ⟨0, hk⟩ q t ht
      have hmul : I.chain.theta ⟨0, hk⟩ t q * y ⟨0, hk⟩ i ⟨t, ht'⟩ q =
          I.chain.prob (I.chain.reach ⟨0, hk⟩ ⟨t + 1, ht⟩ q) * (I.c i : ℝ) -
          ∑ s ∈ Finset.Iic (⟨t, ht'⟩ : Fin T), ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (fun d => (⟨t + 1, ht⟩ : Fin T) ≤ d ⟨0, hk⟩)
                (I.chain.reach ⟨0, hk⟩ s q) * u ⟨0, hk⟩ j s q := by
        rw [← hih, mul_sub, ← mul_assoc, hprob, hstep_sum]
      linarith
  | succ k ihk =>
    intro hk t
    induction t with
    | zero =>
      intro ht q
      have hk' : k < K := by omega
      have hq0 : (⟨0, ht⟩ : Fin T) = ⟨0, q.pos⟩ := rfl
      rw [hq0]
      have hstg := h.stage i k hk q
      have hIic0 : Finset.Iic (⟨0, q.pos⟩ : Fin T) = {⟨0, q.pos⟩} := by
        ext s; simp [Fin.le_def, Fin.ext_iff]
      rw [hIic0, Finset.sum_singleton]
      have hhead : ∑ j, (I.a i j : ℝ) *
          I.chain.condProb (fun d => (⟨0, q.pos⟩ : Fin T) ≤ d ⟨k + 1, hk⟩)
            (I.chain.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) * u ⟨k + 1, hk⟩ j ⟨0, q.pos⟩ q =
          ∑ j, (I.a i j : ℝ) * u ⟨k + 1, hk⟩ j ⟨0, q.pos⟩ q := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, condProb_self_mul_u I h ⟨k + 1, hk⟩ j ⟨0, q.pos⟩ q]
      rw [hhead]
      -- Substitute IH at (k, q, p) into stage equation
      have hih_sum :
          ∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) * y ⟨k, hk'⟩ i q p =
          (∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
            (I.chain.prob (I.chain.reach ⟨k, hk'⟩ q p) * (I.c i : ℝ))) -
          (∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
            ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k, hk'⟩), ∑ s, ∑ r, ∑ j,
              (I.a i j : ℝ) *
                I.chain.condProb (I.chain.reach ⟨k, hk'⟩ q p) (I.chain.reach ℓ s r) * u ℓ j s r) -
          (∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
            ∑ s ∈ Finset.Iic q, ∑ j,
              (I.a i j : ℝ) *
                I.chain.condProb (fun d => q ≤ d ⟨k, hk'⟩) (I.chain.reach ⟨k, hk'⟩ s p) *
                  u ⟨k, hk'⟩ j s p) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hihp := ihk hk' (q : ℕ) q.isLt p
        simp only [Fin.eta] at hihp
        rw [← hihp]; ring
      -- Term 1: constant term
      have hT1 :
          ∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
            (I.chain.prob (I.chain.reach ⟨k, hk'⟩ q p) * (I.c i : ℝ)) =
          I.chain.prob (I.chain.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) * (I.c i : ℝ) := by
        rw [← sum_one_sub_theta_prob_reach I.chain k hk q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by ring
      -- Term 2: ℓ < k terms
      have hT2 :
          ∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
            ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k, hk'⟩), ∑ s, ∑ r, ∑ j,
              (I.a i j : ℝ) *
                I.chain.condProb (I.chain.reach ⟨k, hk'⟩ q p) (I.chain.reach ℓ s r) * u ℓ j s r =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k, hk'⟩), ∑ s, ∑ r, ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (I.chain.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) (I.chain.reach ℓ s r) *
                u ℓ j s r := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs := sum_one_sub_theta_condProb_earlier I.chain k hk q hℓ s r
        calc ∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
              ((I.a i j : ℝ) *
                I.chain.condProb (I.chain.reach ⟨k, hk'⟩ q p) (I.chain.reach ℓ s r) * u ℓ j s r)
            = (I.a i j : ℝ) *
              (∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
                I.chain.condProb (I.chain.reach ⟨k, hk'⟩ q p) (I.chain.reach ℓ s r)) * u ℓ j s r := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => by ring
          _ = (I.a i j : ℝ) *
              I.chain.condProb (I.chain.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q) (I.chain.reach ℓ s r) *
                u ℓ j s r := by rw [hs]
      -- Term 3: ℓ = k term
      have hT3 :
          ∑ p, (1 - I.chain.theta ⟨k, hk'⟩ (q : ℕ) p) *
            ∑ s ∈ Finset.Iic q, ∑ j,
              (I.a i j : ℝ) *
                I.chain.condProb (fun d => q ≤ d ⟨k, hk'⟩) (I.chain.reach ⟨k, hk'⟩ s p) *
                  u ⟨k, hk'⟩ j s p =
          ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (I.chain.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q)
                (I.chain.reach ⟨k, hk'⟩ s p) * u ⟨k, hk'⟩ j s p := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hsub : ∀ s : Fin T, s ∉ Finset.Iic q →
            ∑ p, ∑ j, (I.a i j : ℝ) *
              I.chain.condProb (I.chain.reach ⟨k + 1, hk⟩ ⟨0, q.pos⟩ q)
                (I.chain.reach ⟨k, hk'⟩ s p) * u ⟨k, hk'⟩ j s p = 0 := by
          intro s hs
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun j _ => ?_
          rw [condProb_next_of_gt I.chain k hk q p s (by simpa using hs)]
          ring
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic q)) (fun s _ hs => hsub s hs)]
        refine Finset.sum_congr rfl fun s hs => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← one_sub_theta_condProb_same I.chain k hk q p s (Finset.mem_Iic.mp hs)]
        ring
      -- Combine ℓ < k and ℓ = k into ℓ < k + 1
      have hfilt : Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k + 1, hk⟩) =
          insert ⟨k, hk'⟩ (Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k, hk'⟩)) := by
        ext ℓ; simp [Fin.lt_def, Fin.ext_iff]; omega
      have hnot : (⟨k, hk'⟩ : Fin K) ∉ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k, hk'⟩) := by
        simp [Fin.lt_def]
      rw [hfilt, Finset.sum_insert hnot]
      rw [hT1, hT2, hT3] at hih_sum
      linarith
    | succ t iht =>
      intro ht q
      have ht' : t < T := by omega
      have hper := h.period i ⟨k + 1, hk⟩ q t ht
      have hih := iht ht' q
      have hIic : Finset.Iic (⟨t + 1, ht⟩ : Fin T) =
          insert ⟨t + 1, ht⟩ (Finset.Iic (⟨t, ht'⟩ : Fin T)) := by
        ext s; simp [Fin.le_def, Fin.ext_iff]; omega
      have hnot : (⟨t + 1, ht⟩ : Fin T) ∉ Finset.Iic (⟨t, ht'⟩ : Fin T) := by
        simp [Fin.le_def]
      rw [hIic, Finset.sum_insert hnot]
      have hhead : ∑ j, (I.a i j : ℝ) *
          I.chain.condProb (fun d => (⟨t + 1, ht⟩ : Fin T) ≤ d ⟨k + 1, hk⟩)
            (I.chain.reach ⟨k + 1, hk⟩ ⟨t + 1, ht⟩ q) * u ⟨k + 1, hk⟩ j ⟨t + 1, ht⟩ q =
          ∑ j, (I.a i j : ℝ) * u ⟨k + 1, hk⟩ j ⟨t + 1, ht⟩ q := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, condProb_self_mul_u I h ⟨k + 1, hk⟩ j ⟨t + 1, ht⟩ q]
      rw [hhead]
      have hstep_earlier :
          I.chain.theta ⟨k + 1, hk⟩ t q *
            (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k + 1, hk⟩), ∑ s, ∑ p, ∑ j,
              (I.a i j : ℝ) *
                I.chain.condProb (I.chain.reach ⟨k + 1, hk⟩ ⟨t, ht'⟩ q) (I.chain.reach ℓ s p) *
                u ℓ j s p) =
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k + 1, hk⟩), ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (I.chain.reach ⟨k + 1, hk⟩ ⟨t + 1, ht⟩ q) (I.chain.reach ℓ s p) *
              u ℓ j s p := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
        refine Finset.sum_congr rfl fun s _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← theta_mul_condProb_earlier I.chain hℓ q s p t ht]
        ring
      have hstep_same :
          I.chain.theta ⟨k + 1, hk⟩ t q *
            ∑ s ∈ Finset.Iic (⟨t, ht'⟩ : Fin T), ∑ j,
              (I.a i j : ℝ) *
                I.chain.condProb (fun d => (⟨t, ht'⟩ : Fin T) ≤ d ⟨k + 1, hk⟩)
                  (I.chain.reach ⟨k + 1, hk⟩ s q) * u ⟨k + 1, hk⟩ j s q =
          ∑ s ∈ Finset.Iic (⟨t, ht'⟩ : Fin T), ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (fun d => (⟨t + 1, ht⟩ : Fin T) ≤ d ⟨k + 1, hk⟩)
                (I.chain.reach ⟨k + 1, hk⟩ s q) * u ⟨k + 1, hk⟩ j s q := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have hst : s ≤ ⟨t, ht'⟩ := Finset.mem_Iic.mp hs
        rw [← theta_mul_condProb_same I.chain ⟨k + 1, hk⟩ q s t ht hst]
        ring
      have hprob := theta_mul_prob_reach I.chain ⟨k + 1, hk⟩ q t ht
      have hmul : I.chain.theta ⟨k + 1, hk⟩ t q * y ⟨k + 1, hk⟩ i ⟨t, ht'⟩ q =
          I.chain.prob (I.chain.reach ⟨k + 1, hk⟩ ⟨t + 1, ht⟩ q) * (I.c i : ℝ) -
          (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < ⟨k + 1, hk⟩), ∑ s, ∑ p, ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (I.chain.reach ⟨k + 1, hk⟩ ⟨t + 1, ht⟩ q) (I.chain.reach ℓ s p) *
              u ℓ j s p) -
          ∑ s ∈ Finset.Iic (⟨t, ht'⟩ : Fin T), ∑ j,
            (I.a i j : ℝ) *
              I.chain.condProb (fun d => (⟨t + 1, ht⟩ : Fin T) ≤ d ⟨k + 1, hk⟩)
                (I.chain.reach ⟨k + 1, hk⟩ s q) * u ⟨k + 1, hk⟩ j s q := by
        rw [← hih, mul_sub, mul_sub, ← mul_assoc, hprob, hstep_earlier, hstep_same]
      linarith

end LemmaB3Proof

end LemmaB3Aux

theorem solution {R J : Type*} [Fintype J] {K T : ℕ} (I : Instance R J K T)
    {y : Fin K → R → Fin T → Fin T → ℝ} {u : Fin K → J → Fin T → Fin T → ℝ}
    {w : Fin K → Fin T → Fin T → ℝ} (h : I.IsFeasible12 y u w) (i : R) (k : Fin K) (t q : Fin T) :
    I.chain.prob (I.chain.reach k t q) * (I.c i : ℝ) -
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => ℓ < k), ∑ s, ∑ p, ∑ j,
          (I.a i j : ℝ) * I.chain.condProb (I.chain.reach k t q) (I.chain.reach ℓ s p) * u ℓ j s p) -
        ∑ s ∈ Finset.Iic t, ∑ j,
          (I.a i j : ℝ) * I.chain.condProb (fun d => t ≤ d k) (I.chain.reach k s q) * u k j s q =
      y k i t q := by
  exact LemmaB3Aux.lemma_B_3_aux I h i k.1 k.2 t.1 t.2 q
