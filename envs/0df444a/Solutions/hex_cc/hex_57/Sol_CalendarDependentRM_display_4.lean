-- Prove2me | solution 1 for CalendarDependentRM.display_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T16:05:08.542474+00:00
-- url     : https://prove2.me/submissions/69fd6d44-b50c-4e59-8ec9-f52704028d0a

import Mathlib
import Definitions.hex_88.hex_c5.Def_CalendarDependentRM_PolicyRun

open MeasureTheory ProbabilityTheory
open scoped Classical
open CalendarDependentRM

namespace Display4Aux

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
  have hmk_eq : ∀ x, mk x m₀ = x := fun x => by simp [mk, Equiv.piSplitAt_symm_apply]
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
  have hS1_not : m₀ ∉ Finset.univ.filter (fun m : Fin K => (m : ℕ) < n) := by simp [m₀]
  have hS2 : Finset.univ.filter (fun m : Fin K => n ≤ (m : ℕ)) =
      insert m₀ (Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ))) := by
    ext m; simp [m₀, Fin.ext_iff]; omega
  have hS2_not : m₀ ∉ Finset.univ.filter (fun m : Fin K => n + 1 ≤ (m : ℕ)) := by simp [m₀]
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

lemma sum_pathProb_stage_ge (k : Fin K) (t q : Fin T)
    {f : (Fin K → Fin T) → ℝ}
    (hf : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → f d₁ = f d₂) :
    ∑ d, (if C.reach k t q d then f d * C.pathProb d else 0) =
    (∑ d, if C.prev d k = q then f d * C.pathProb d else 0) * C.tail k q (t : ℕ) := by
  let f' : (Fin K → Fin T) → ℝ := fun d => if C.prev d k = q then f d else 0
  have hf' : ∀ d₁ d₂, (∀ m : Fin K, m < k → d₁ m = d₂ m) → f' d₁ = f' d₂ := by
    intro d₁ d₂ h
    simp only [f', prev_congr C h, hf d₁ d₂ h]
  have hstep := sum_pathProb_stage C k hf' (fun _ x => if t ≤ x then 1 else 0)
  have hL : ∑ d, (if C.reach k t q d then f d * C.pathProb d else 0) =
      ∑ d, f' d * (if t ≤ d k then (1 : ℝ) else 0) * C.pathProb d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold DemandChain.reach
    simp only [f']
    by_cases h1 : C.prev d k = q <;> by_cases h2 : t ≤ d k <;> simp [h1, h2]
  have htail : (∑ x : Fin T, (if t ≤ x then (1 : ℝ) else 0) * C.trans k q x) =
      C.tail k q (t : ℕ) := by
    unfold DemandChain.tail
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (t : ℕ) ≤ (x : ℕ)
    · rw [if_pos (Fin.le_def.mpr h), if_pos h, one_mul]
    · have h' : ¬ t ≤ x := fun hle => h (Fin.le_def.mp hle)
      rw [if_neg h', if_neg h, zero_mul]
  have hR : ∑ d, f' d * (∑ x, (if t ≤ x then (1 : ℝ) else 0) * C.trans k (C.prev d k) x) *
        C.pathProb d =
      (∑ d, if C.prev d k = q then f d * C.pathProb d else 0) * C.tail k q (t : ℕ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f']
    split_ifs with h1
    · rw [h1, htail]; ring
    · ring
  rw [hL, hstep, hR]

end DemandChainMarkov

section PathwiseCapacity

variable {R J : Type*} [Fintype J] [MeasurableSpace J]
  {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (run : PolicyRun I γ x P)

lemma N_nonneg (i : R) (k : Fin K) (t q : Fin T) (ω : Ω) : 0 ≤ run.N i k t q ω := by
  unfold PolicyRun.N
  split_ifs <;> norm_num

noncomputable def stepBound (i : R) (n : ℕ) (ω : Ω) : ℝ :=
  if h : n < T * K then
    have hT : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    let k : Fin K := ⟨n / T, Nat.div_lt_of_lt_mul h⟩
    let t : Fin T := ⟨n % T, Nat.mod_lt n hT⟩
    if t ≤ run.D k ω then run.N i k t (run.Dprev k ω) ω else 0
  else 0

lemma stepBound_nonneg (i : R) (n : ℕ) (ω : Ω) : 0 ≤ stepBound run i n ω := by
  unfold stepBound
  by_cases h : n < T * K
  · rw [dif_pos h]
    dsimp only
    split_ifs
    · exact N_nonneg run i _ _ _ ω
    · exact le_rfl
  · rw [dif_neg h]

lemma capacity_le_rem_add_stepBound (i : R) (ω : Ω) :
    ∀ n, (I.c i : ℝ) ≤ (run.rem ω n i : ℝ) + ∑ m ∈ Finset.range n, stepBound run i m ω := by
  intro n
  induction n with
  | zero => simp [PolicyRun.rem]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    unfold PolicyRun.rem
    by_cases h : n < T * K
    · rw [dif_pos h]
      have hT : 0 < T := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      have hk : n / T < K := Nat.div_lt_of_lt_mul h
      have ht : n % T < T := Nat.mod_lt n hT
      let k : Fin K := ⟨n / T, hk⟩
      let t : Fin T := ⟨n % T, ht⟩
      by_cases hcond : t ≤ run.D k ω ∧
          run.will k t (run.req k t ω) (run.Dprev k ω) ω = true ∧
          I.Servable (run.rem ω n) (run.req k t ω)
      · rw [if_pos hcond]
        unfold Instance.consume
        by_cases hi : i ∈ I.A (run.req k t ω)
        · rw [if_pos hi]
          have h1 : 1 ≤ run.rem ω n i := hcond.2.2 i hi
          have hcast : ((run.rem ω n i - 1 : ℕ) : ℝ) = (run.rem ω n i : ℝ) - 1 := by
            rw [Nat.cast_sub h1, Nat.cast_one]
          have hsb : stepBound run i n ω = 1 := by
            unfold stepBound
            rw [dif_pos h, if_pos hcond.1]
            unfold PolicyRun.N
            rw [if_pos ⟨hi, hcond.2.1⟩]
          rw [hcast, hsb]
          linarith
        · rw [if_neg hi]
          linarith [stepBound_nonneg run i n ω]
      · rw [if_neg hcond]
        linarith [stepBound_nonneg run i n ω]
    · rw [dif_neg h]
      linarith [stepBound_nonneg run i n ω]

lemma sum_stepBound_before (i : R) (k : Fin K) (t q : Fin T) (ω : Ω)
    (hω : ω ∈ run.Psi k t q) :
    ∑ m ∈ Finset.range ((k : ℕ) * T + (t : ℕ)), stepBound run i m ω ≤
      run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω := by
  have hT : 0 < T := t.pos
  rw [Finset.sum_range_add]
  refine add_le_add ?_ ?_
  · -- First part: m < k * T equals run.U i k ω
    have hU : run.U i (k : ℕ) ω =
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∑ s : Fin T,
          if s ≤ run.D ℓ ω then run.N i ℓ s (run.Dprev ℓ ω) ω else 0 := by
      unfold PolicyRun.U
      refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (run.Dprev ℓ ω)]
      · unfold PolicyRun.Psi
        by_cases hs : s ≤ run.D ℓ ω
        · rw [if_pos ⟨hs, rfl⟩, if_pos hs]
        · rw [if_neg (fun h => hs h.1), if_neg hs]
      · intro p _ hp
        rw [if_neg (fun h => hp h.2.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hU]
    -- Reindex range (k * T) via (ℓ, s) ↦ ℓ * T + s
    let S := (Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ))) ×ˢ (Finset.univ : Finset (Fin T))
    rw [← Finset.sum_product']
    refine le_of_eq (Finset.sum_bij'
      (fun m _ => (⟨m / T, Nat.div_lt_of_lt_mul (lt_trans (Finset.mem_range.mp ‹_›)
        (by nlinarith [k.isLt, hT]))⟩, ⟨m % T, Nat.mod_lt m hT⟩))
      (fun p _ => (p.1 : ℕ) * T + (p.2 : ℕ))
      ?_ ?_ ?_ ?_ ?_)
    · intro m hm
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm), trivial⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_range]
      have h1 : (p.1 : ℕ) + 1 ≤ (k : ℕ) := hp.1
      nlinarith [p.2.isLt]
    · intro m _
      dsimp only
      exact Nat.div_add_mod' m T
    · intro p _
      ext
      · dsimp only
        rw [mul_comm (p.1 : ℕ) T, Nat.mul_add_div hT, Nat.div_eq_of_lt p.2.isLt, add_zero]
      · dsimp only
        rw [mul_comm (p.1 : ℕ) T, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    · intro m hm
      rw [Finset.mem_range] at hm
      have hm_lt : m < T * K := by nlinarith [k.isLt]
      unfold stepBound
      rw [dif_pos hm_lt]
  · -- Second part: k * T + s for s < t is ≤ ∑ s ≤ t, N i k s q ω
    have hEq : ∑ s ∈ Finset.range (t : ℕ), stepBound run i ((k : ℕ) * T + s) ω =
        ∑ s ∈ Finset.Iio t, run.N i k s q ω := by
      refine Finset.sum_bij'
        (fun s hs => ⟨s, lt_trans (Finset.mem_range.mp hs) t.isLt⟩)
        (fun s _ => (s : ℕ))
        ?_ ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Iio.mpr hs
      · intro s hs; rw [Finset.mem_range]; exact Fin.lt_def.mp (Finset.mem_Iio.mp hs)
      · intro s _; rfl
      · intro s _; exact Fin.eta s _
      · intro s hs
        rw [Finset.mem_range] at hs
        have hlt : (k : ℕ) * T + s < T * K := by
          have hk1 : (k : ℕ) + 1 ≤ K := k.isLt
          nlinarith [t.isLt]
        unfold stepBound
        rw [dif_pos hlt]
        have hdiv : ((k : ℕ) * T + s) / T = (k : ℕ) := by
          rw [mul_comm (k : ℕ) T, Nat.mul_add_div hT, Nat.div_eq_of_lt (lt_trans hs t.isLt),
            add_zero]
        have hmod : ((k : ℕ) * T + s) % T = s := by
          rw [mul_comm (k : ℕ) T, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans hs t.isLt)]
        have hk_eq : (⟨((k : ℕ) * T + s) / T, Nat.div_lt_of_lt_mul hlt⟩ : Fin K) = k :=
          Fin.ext hdiv
        have ht_eq : (⟨((k : ℕ) * T + s) % T, Nat.mod_lt _ hT⟩ : Fin T) =
            ⟨s, lt_trans hs t.isLt⟩ := Fin.ext hmod
        simp only [hk_eq, ht_eq]
        have hle : (⟨s, lt_trans hs t.isLt⟩ : Fin T) ≤ run.D k ω :=
          le_trans (le_of_lt (show (⟨s, lt_trans hs t.isLt⟩ : Fin T) < t from hs)) hω.1
        rw [if_pos hle, hω.2]
    rw [hEq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_Iic.mpr (le_of_lt (Finset.mem_Iio.mp hs)))
      (fun s _ _ => N_nonneg run i k s q ω)

lemma servable_of_lt_capacity (k : Fin K) (t q : Fin T) (j : J) (ω : Ω)
    (hω : ω ∈ run.Psi k t q)
    (hlt : ∀ i ∈ I.A j, run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω < (I.c i : ℝ)) :
    run.G k t j ω := by
  intro i hi
  have h1 := capacity_le_rem_add_stepBound run i ω ((k : ℕ) * T + (t : ℕ))
  have h2 := sum_stepBound_before run i k t q ω hω
  have h3 := hlt i hi
  have hpos : (0 : ℝ) < (run.rem ω ((k : ℕ) * T + (t : ℕ)) i : ℝ) := by linarith
  exact Nat.cast_pos.mp hpos

end PathwiseCapacity

section ConditionalIdentity

variable {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (run : PolicyRun I γ x P)

lemma discrete_J : DiscreteMeasurableSpace J :=
  ⟨fun s => s.to_countable.measurableSet⟩

def X_D (ω : Ω) : Fin K → Fin T := fun m => run.D m ω

def X_S_all (ω : Ω) : Fin K × Fin T → J × (J → Fin T → Bool) :=
  fun s => (run.req s.1 s.2 ω, fun j q => run.will s.1 s.2 j q ω)

omit [MeasurableSingletonClass J] in
lemma measurable_X_D : Measurable (X_D run) :=
  measurable_pi_lambda _ fun m => run.measurable_D m

omit [MeasurableSingletonClass J] in
lemma measurable_X_S_all : Measurable (X_S_all run) :=
  measurable_pi_lambda _ fun s =>
    (run.measurable_req s.1 s.2).prodMk
      (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun q => run.measurable_will s.1 s.2 j q)

noncomputable def detN (i : R) (k : Fin K) (t q : Fin T)
    (sl : Fin K × Fin T → J × (J → Fin T → Bool)) : ℝ :=
  if i ∈ I.A (sl (k, t)).1 ∧ (sl (k, t)).2 (sl (k, t)).1 q = true then 1 else 0

noncomputable def detU (i : R) (m : ℕ) (d : Fin K → Fin T)
    (sl : Fin K × Fin T → J × (J → Fin T → Bool)) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < m), ∑ s, ∑ p,
    if I.chain.reach ℓ s p d then detN (I := I) i ℓ s p sl else 0

def detOverBudget (i : R) (k : Fin K) (t q : Fin T) (d : Fin K → Fin T)
    (sl : Fin K × Fin T → J × (J → Fin T → Bool)) : Prop :=
  (I.c i : ℝ) ≤ detU (I := I) i (k : ℕ) d sl + ∑ s ∈ Finset.Iic t, detN (I := I) i k s q sl

omit [MeasurableSingletonClass J] in
lemma detOverBudget_iff (i : R) (k : Fin K) (t q : Fin T) (ω : Ω) :
    ω ∈ run.overBudget i k t q ↔ detOverBudget (I := I) i k t q (X_D run ω) (X_S_all run ω) := by
  rfl

omit [MeasurableSpace J] [MeasurableSingletonClass J] in
lemma detOverBudget_congr (i : R) (k : Fin K) (t q : Fin T) {d₁ d₂ : Fin K → Fin T}
    (h : ∀ m : Fin K, m < k → d₁ m = d₂ m) (sl : Fin K × Fin T → J × (J → Fin T → Bool)) :
    detOverBudget (I := I) i k t q d₁ sl ↔ detOverBudget (I := I) i k t q d₂ sl := by
  unfold detOverBudget detU
  have hU : ∀ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∀ s p,
      (I.chain.reach ℓ s p d₁ ↔ I.chain.reach ℓ s p d₂) := by
    intro ℓ hℓ s p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    have hℓk : ℓ < k := hℓ
    unfold DemandChain.reach
    rw [h ℓ hℓk, prev_congr I.chain (fun m hm => h m (lt_trans hm hℓk))]
  have hsum :
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∑ s, ∑ p,
        if I.chain.reach ℓ s p d₁ then detN (I := I) i ℓ s p sl else 0) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K => (ℓ : ℕ) < (k : ℕ)), ∑ s, ∑ p,
        if I.chain.reach ℓ s p d₂ then detN (I := I) i ℓ s p sl else 0) :=
    Finset.sum_congr rfl fun ℓ hℓ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun p _ => by simp [hU ℓ hℓ s p]
  rw [hsum]

lemma measurableSet_overBudget (i : R) (k : Fin K) (t q : Fin T) :
    MeasurableSet (run.overBudget i k t q) := by
  have : DiscreteMeasurableSpace J := discrete_J
  have hpre : run.overBudget i k t q =
      (fun ω => (X_D run ω, X_S_all run ω)) ⁻¹' {p | detOverBudget (I := I) i k t q p.1 p.2} := by
    ext ω; rfl
  rw [hpre]
  exact ((measurable_X_D run).prodMk (measurable_X_S_all run)) (MeasurableSet.of_discrete)

omit [MeasurableSingletonClass J] in
lemma measureReal_D_event (A : (Fin K → Fin T) → Prop) :
    P.real {ω | A (X_D run ω)} = I.chain.prob A := by
  let S : Finset (Fin K → Fin T) := Finset.univ.filter A
  have hEq : {ω | A (X_D run ω)} = ⋃ d ∈ S, {ω | ∀ m, run.D m ω = d m} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨X_D run ω, h, fun _ => rfl⟩
    · rintro ⟨d, hd, hEq⟩; rwa [show X_D run ω = d from funext hEq]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin K → Fin T))
      (fun d => {ω | ∀ m, run.D m ω = d m}) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun m => (h1 m).symm.trans (h2 m))
  have hmeas : ∀ d ∈ S, MeasurableSet {ω | ∀ m, run.D m ω = d m} := fun d _ => by
    have : {ω | ∀ m, run.D m ω = d m} = (X_D run) ⁻¹' {d} := by ext ω; simp [X_D, funext_iff]
    rw [this]; exact measurable_X_D run (MeasurableSet.of_discrete)
  rw [hEq, measureReal_biUnion_finset hdisj hmeas]
  unfold DemandChain.prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp [run.law_D d]

lemma measureReal_D_inter_overBudget (i : R) (k : Fin K) (t q : Fin T)
    (A : (Fin K → Fin T) → Prop) :
    P.real ({ω | A (X_D run ω)} ∩ run.overBudget i k t q) =
    ∑ d : Fin K → Fin T, if A d then
      P.real {ω | detOverBudget (I := I) i k t q d (X_S_all run ω)} * I.chain.pathProb d
    else 0 := by
  have : DiscreteMeasurableSpace J := discrete_J
  let S : Finset (Fin K → Fin T) := Finset.univ.filter A
  have hEq : {ω | A (X_D run ω)} ∩ run.overBudget i k t q =
      ⋃ d ∈ S, ((X_D run) ⁻¹' {d} ∩ (X_S_all run) ⁻¹' {sl | detOverBudget (I := I) i k t q d sl}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_singleton_iff, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hA, hob⟩
      exact ⟨X_D run ω, hA, rfl, hob⟩
    · rintro ⟨d, hd, hEq, hob⟩
      exact ⟨hEq ▸ hd, (detOverBudget_iff run i k t q ω).mpr (hEq ▸ hob)⟩
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin K → Fin T))
      (fun d => (X_D run) ⁻¹' {d} ∩ (X_S_all run) ⁻¹' {sl | detOverBudget (I := I) i k t q d sl}) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, _⟩ ⟨h2, _⟩
    exact hne (h1.symm.trans h2)
  have hmeas : ∀ d ∈ S, MeasurableSet
      ((X_D run) ⁻¹' {d} ∩ (X_S_all run) ⁻¹' {sl | detOverBudget (I := I) i k t q d sl}) :=
    fun d _ => (measurable_X_D run (MeasurableSet.of_discrete)).inter
      (measurable_X_S_all run (MeasurableSet.of_discrete))
  rw [hEq, measureReal_biUnion_finset hdisj hmeas, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hA
  · unfold Measure.real
    have hind : IndepFun (X_D run) (X_S_all run) P := run.indep_D
    rw [hind.measure_inter_preimage_eq_mul _ _
      (MeasurableSet.of_discrete) (MeasurableSet.of_discrete), ENNReal.toReal_mul]
    have hD : (P ((X_D run) ⁻¹' {d})).toReal = I.chain.pathProb d := by
      have : (X_D run) ⁻¹' {d} = {ω | ∀ m, run.D m ω = d m} := by ext ω; simp [X_D, funext_iff]
      rw [this]
      exact run.law_D d
    rw [hD, mul_comm]
    rfl
  · rfl

lemma cond_Psi_overBudget_eq_cond_Dprev (i : R) (k : Fin K) (t q : Fin T)
    (hpos : 0 < I.chain.prob (I.chain.reach k t q)) :
    (ProbabilityTheory.cond P (run.Psi k t q)).real (run.overBudget i k t q) =
    (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) := by
  have hmeas_psi : MeasurableSet (run.Psi k t q) := by
    have : run.Psi k t q = (X_D run) ⁻¹' {d | I.chain.reach k t q d} := by ext ω; rfl
    rw [this]; exact measurable_X_D run (MeasurableSet.of_discrete)
  have hmeas_prev : MeasurableSet {ω | run.Dprev k ω = q} := by
    have : {ω | run.Dprev k ω = q} = (X_D run) ⁻¹' {d | I.chain.prev d k = q} := by ext ω; rfl
    rw [this]; exact measurable_X_D run (MeasurableSet.of_discrete)
  have hnum : P.real (run.Psi k t q ∩ run.overBudget i k t q) =
      P.real ({ω | run.Dprev k ω = q} ∩ run.overBudget i k t q) * I.chain.tail k q (t : ℕ) := by
    have h1 := measureReal_D_inter_overBudget run i k t q (I.chain.reach k t q)
    have h2 := measureReal_D_inter_overBudget run i k t q (fun d => I.chain.prev d k = q)
    have hpsi_eq : run.Psi k t q = {ω | I.chain.reach k t q (X_D run ω)} := by ext ω; rfl
    have hprev_eq : {ω | run.Dprev k ω = q} = {ω | I.chain.prev (X_D run ω) k = q} := by ext ω; rfl
    rw [hpsi_eq, h1, hprev_eq, h2]
    convert sum_pathProb_stage_ge I.chain k t q (f := fun d =>
      P.real {ω | detOverBudget (I := I) i k t q d (X_S_all run ω)}) (fun d₁ d₂ h => by
        congr 1; ext ω
        exact detOverBudget_congr (I := I) i k t q h (X_S_all run ω))
  have hden : P.real (run.Psi k t q) =
      P.real {ω | run.Dprev k ω = q} * I.chain.tail k q (t : ℕ) := by
    have hpsi_eq : run.Psi k t q = {ω | I.chain.reach k t q (X_D run ω)} := by ext ω; rfl
    have hprev_eq : {ω | run.Dprev k ω = q} = {ω | I.chain.prev (X_D run ω) k = q} := by ext ω; rfl
    rw [hpsi_eq, measureReal_D_event run, hprev_eq,
        measureReal_D_event run (fun d => I.chain.prev d k = q)]
    have h := sum_pathProb_stage_ge I.chain k t q (f := fun _ => (1 : ℝ)) (fun _ _ _ => rfl)
    simp only [one_mul] at h
    unfold DemandChain.prob
    convert h
  have hpsi_pos : 0 < P.real (run.Psi k t q) := by
    have hpsi_eq : run.Psi k t q = {ω | I.chain.reach k t q (X_D run ω)} := by ext ω; rfl
    rw [hpsi_eq, measureReal_D_event run]
    exact hpos
  have htail_ne : I.chain.tail k q (t : ℕ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hden; linarith
  simp only [Measure.real]
  rw [ProbabilityTheory.cond_apply hmeas_psi, ProbabilityTheory.cond_apply hmeas_prev,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv]
  change (P.real (run.Psi k t q))⁻¹ * P.real (run.Psi k t q ∩ run.overBudget i k t q) =
    (P.real {ω | run.Dprev k ω = q})⁻¹ * P.real ({ω | run.Dprev k ω = q} ∩ run.overBudget i k t q)
  rw [hnum, hden, mul_inv]
  field_simp [htail_ne]

end ConditionalIdentity

end Display4Aux

theorem solution {R J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {K T : ℕ} {I : Instance R J K T} {γ : ℝ} {x : Fin K → J → Fin T → Fin T → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (run : PolicyRun I γ x P) (k : Fin K) (t q : Fin T) (j : J)
    (hpos : 0 < I.chain.prob (I.chain.reach k t q)) :
    (ProbabilityTheory.cond P (run.Psi k t q)).real
        {ω | ∀ i ∈ I.A j, run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω < (I.c i : ℝ)} ≤
      (ProbabilityTheory.cond P (run.Psi k t q)).real {ω | run.G k t j ω} ∧
    (ProbabilityTheory.cond P (run.Psi k t q)).real
        {ω | ∀ i ∈ I.A j, run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω < (I.c i : ℝ)} =
      1 - (ProbabilityTheory.cond P (run.Psi k t q)).real
        {ω | ∃ i ∈ I.A j, ω ∈ run.overBudget i k t q} ∧
    1 - ∑ i ∈ I.A j, (ProbabilityTheory.cond P (run.Psi k t q)).real (run.overBudget i k t q) ≤
      1 - (ProbabilityTheory.cond P (run.Psi k t q)).real
        {ω | ∃ i ∈ I.A j, ω ∈ run.overBudget i k t q} ∧
    1 - ∑ i ∈ I.A j, (ProbabilityTheory.cond P (run.Psi k t q)).real (run.overBudget i k t q) =
      1 - ∑ i ∈ I.A j,
        (ProbabilityTheory.cond P {ω | run.Dprev k ω = q}).real (run.overBudget i k t q) := by
  have hmeas_psi : MeasurableSet (run.Psi k t q) := by
    have : run.Psi k t q = (Display4Aux.X_D run) ⁻¹' {d | I.chain.reach k t q d} := by ext ω; rfl
    rw [this]; exact Display4Aux.measurable_X_D run (MeasurableSet.of_discrete)
  have hpsi_ne : P (run.Psi k t q) ≠ 0 := by
    intro h0
    have hreal : P.real (run.Psi k t q) = 0 := by simp [Measure.real, h0]
    have hEq : run.Psi k t q = {ω | I.chain.reach k t q (Display4Aux.X_D run ω)} := by ext ω; rfl
    rw [hEq, Display4Aux.measureReal_D_event run] at hreal
    linarith
  have : IsProbabilityMeasure (ProbabilityTheory.cond P (run.Psi k t q)) :=
    ProbabilityTheory.cond_isProbabilityMeasure hpsi_ne
  let Q := ProbabilityTheory.cond P (run.Psi k t q)
  let A_lt : Set Ω :=
    {ω | ∀ i ∈ I.A j, run.U i (k : ℕ) ω + ∑ s ∈ Finset.Iic t, run.N i k s q ω < (I.c i : ℝ)}
  let A_ge : Set Ω := {ω | ∃ i ∈ I.A j, ω ∈ run.overBudget i k t q}
  have hAge_eq : A_ge = ⋃ i ∈ I.A j, run.overBudget i k t q := by
    ext ω; simp [A_ge]
  have hAlt_eq : A_lt = A_geᶜ := by
    ext ω
    simp only [A_lt, A_ge, Set.mem_compl_iff, Set.mem_ofPred_eq, PolicyRun.overBudget, not_exists,
      not_and, not_le]
  have hmeas_Age : MeasurableSet A_ge := by
    rw [hAge_eq]
    exact Finset.measurableSet_biUnion _ fun i _ => Display4Aux.measurableSet_overBudget run i k t q
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: Q.real A_lt ≤ Q.real {G k t j}
    have hsub : run.Psi k t q ∩ A_lt ⊆ run.Psi k t q ∩ {ω | run.G k t j ω} := by
      rintro ω ⟨hψ, hlt⟩
      exact ⟨hψ, Display4Aux.servable_of_lt_capacity run k t q j ω hψ hlt⟩
    change Q.real A_lt ≤ Q.real {ω | run.G k t j ω}
    refine ENNReal.toReal_mono (measure_ne_top Q _) ?_
    simp only [Q]
    rw [ProbabilityTheory.cond_apply hmeas_psi, ProbabilityTheory.cond_apply hmeas_psi]
    gcongr
  · -- Conjunct 2: Q.real A_lt = 1 - Q.real A_ge
    change Q.real A_lt = 1 - Q.real A_ge
    rw [hAlt_eq, probReal_compl_eq_one_sub hmeas_Age]
  · -- Conjunct 3: 1 - ∑ Q.real (overBudget i) ≤ 1 - Q.real A_ge
    change 1 - ∑ i ∈ I.A j, Q.real (run.overBudget i k t q) ≤ 1 - Q.real A_ge
    have hunion : Q.real A_ge ≤ ∑ i ∈ I.A j, Q.real (run.overBudget i k t q) := by
      rw [hAge_eq]
      exact measureReal_biUnion_finset_le (I.A j) (fun i => run.overBudget i k t q)
    linarith
  · -- Conjunct 4: conditional on Psi = conditional on Dprev = q
    congr 1
    refine Finset.sum_congr rfl fun i _ =>
      Display4Aux.cond_Psi_overBudget_eq_cond_Dprev run i k t q hpos
