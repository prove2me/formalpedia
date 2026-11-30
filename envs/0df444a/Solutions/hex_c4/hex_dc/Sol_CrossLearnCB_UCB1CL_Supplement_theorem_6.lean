-- Prove2me | solution 1 for CrossLearnCB.UCB1CL.Supplement.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:37:19.729492+00:00
-- url     : https://prove2.me/submissions/0deb0739-60ff-4888-804a-30e04a793596

import Mathlib
import Definitions.hex_2f.hex_f5.Def_CrossLearnCB_UCB1CL_Supplement_AcyclicNumber
import Definitions.hex_85.hex_a9.Def_CrossLearnCB_UCB1CL_Supplement_FixedContextProtocol

open CrossLearnCB
open CrossLearnCB.UCB1CL
open CrossLearnCB.UCB1CL.Supplement
set_option maxHeartbeats 0

/-- Theorem 6, p. 28. Stochastic rewards with an oblivious context sequence.
The asymptotic constant precedes all problem parameters. -/
theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ (K C : ℕ) [NeZero K], 2 ≤ K → 0 < C → ∀ G : Fin C → Fin C → Prop,
    (∀ d, G d d) → ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T : ℕ, T₀ ≤ T →
    ∃ ctx : Fin T → Fin C, ∀ A : Policy K C, A.IsValid → A.IsMeasurable →
      ∃ S : StochInstance K C, S.IsCoordinateIndependent ∧
        c * Real.sqrt ((maxAcyclicNumber G : ℝ) * K * T) ≤
          fixedStochRegret (fun _ => G) ctx S A := by
            exact (open MeasureTheory in
              set_option maxHeartbeats 1000000 in
              by
                classical
                refine ⟨1 / 1000, by norm_num, ?_⟩
                intro K C _ hK hC G hG
                have hbdd : BddAbove {r : ℕ | ∃ v : Fin r → Fin C, Function.Injective v ∧
                    ∀ i j : Fin r, j < i → ¬ G (v i) (v j)} := by
                  refine ⟨C, fun r ⟨v, hv, _⟩ => ?_⟩
                  simpa using Fintype.card_le_of_injective v hv
                have hne : ({r : ℕ | ∃ v : Fin r → Fin C, Function.Injective v ∧
                    ∀ i j : Fin r, j < i → ¬ G (v i) (v j)}).Nonempty :=
                  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
                obtain ⟨v, hvinj, hvac⟩ := Nat.sSup_mem hne hbdd
                set lam := maxAcyclicNumber G with hlam
                change Fin lam → Fin C at v
                have hlam1 : 1 ≤ lam := by
                  have : (1 : ℕ) ∈ {r : ℕ | ∃ v : Fin r → Fin C, Function.Injective v ∧
                      ∀ i j : Fin r, j < i → ¬ G (v i) (v j)} :=
                    ⟨fun _ => ⟨0, hC⟩, fun a b _ => Subsingleton.elim a b,
                      fun i j h => absurd h (by simp [Subsingleton.elim i j])⟩
                  exact le_csSup hbdd this
                have bern : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
                    μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ (∫ x, x ∂μ = p) ∧
                    μ = ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1 := by
                  intro p hp0 hp1
                  refine ⟨ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1,
                    ⟨?_⟩, ?_, ?_, rfl⟩
                  · simp [Measure.add_apply]
                    rw [← ENNReal.ofReal_add (by linarith) hp0]; simp
                  · simp [Measure.add_apply]
                  · rw [integral_add_measure, integral_smul_measure, integral_smul_measure]
                    · simp [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ 1 - p), ENNReal.toReal_ofReal hp0]
                    · exact (integrable_dirac (by simp)).smul_measure (by simp)
                    · exact (integrable_dirac (by simp)).smul_measure (by simp)
                have mkS : ∀ m : Fin K → Fin C → ℝ, (∀ i c, 0 ≤ m i c ∧ m i c ≤ 1) →
                    ∃ S : StochInstance K C, S.IsCoordinateIndependent ∧ (∀ i c, S.mean i c = m i c) ∧
                      ∀ i c, S.F i c = ENNReal.ofReal (1 - m i c) • Measure.dirac 0 +
                        ENNReal.ofReal (m i c) • Measure.dirac 1 := by
                  intro m hm
                  choose F hFp hFs hFm hFeq using fun i c => bern (m i c) (hm i c).1 (hm i c).2
                  let R : Measure (Fin K → Fin C → ℝ) := Measure.pi (fun i => Measure.pi (fun c => F i c))
                  have : IsProbabilityMeasure R := by
                    have : ∀ i, IsProbabilityMeasure (Measure.pi (fun c => F i c)) := fun i => inferInstance
                    exact inferInstance
                  refine ⟨⟨fun _ => 1 / (C : ℝ), F,
                    ⟨fun _ => by positivity, by simp; field_simp⟩, hFp, hFs, fun _ => R, fun _ => inferInstance,
                    ?_⟩, fun _ => rfl, hFm, hFeq⟩
                  intro t i c
                  have h1 := (measurePreserving_eval (fun i => Measure.pi (fun c => F i c)) i).map_eq
                  have h2 := (measurePreserving_eval (fun c => F i c) c).map_eq
                  show Measure.map (fun x : Fin K → Fin C → ℝ => x i c) R = F i c
                  rw [show (fun x : Fin K → Fin C → ℝ => x i c) =
                      (fun y : Fin C → ℝ => y c) ∘ (fun x : Fin K → Fin C → ℝ => x i) from rfl,
                    ← Measure.map_map (measurable_pi_apply c) (measurable_pi_apply i)]
                  exact (congrArg (Measure.map (fun y : Fin C → ℝ => y c)) h1).trans h2
                have changeMeasure : ∀ (X : Type) [Fintype X] (p q f : X → ℝ) (B L : ℝ),
                    (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
                    (∀ x, p x = 0 ↔ q x = 0) →
                    (∑ x, p x) = 1 → (∑ x, q x) = 1 →
                    (∀ x, 0 ≤ f x ∧ f x ≤ B) →
                    (∑ x, p x * Real.log (p x / q x)) ≤ L →
                    (∑ x, q x * f x) ≤ (∑ x, p x * f x) + 2 * B * Real.sqrt L := by
                  intro X instX p q f B L hp hq hs hp1 hq1 hf hL
                  have hB : 0 ≤ B := by
                    by_contra h
                    have hz : ∀ x : X, p x = 0 := by
                      intro x
                      have := hf x
                      linarith
                    simp [hz] at hp1
                  have hscalar : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a = 0 ↔ b = 0) →
                      (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a * Real.log (a / b) - a + b := by
                    intro a b ha hb hab
                    by_cases ha0 : a = 0
                    · have hb0 := hab.mp ha0
                      simp [ha0, hb0]
                    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
                    have hb0 : b ≠ 0 := fun h => ha0 (hab.mpr h)
                    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
                    have hr : 0 < b / a := div_pos hb' ha'
                    have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hr)
                    rw [Real.log_sqrt hr.le, Real.log_div hb0 ha0] at hlog
                    have hprod : a * Real.sqrt (b / a) = Real.sqrt a * Real.sqrt b := by
                      rw [Real.sqrt_div hb]
                      have haS : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha')
                      field_simp
                      nlinarith only [Real.sq_sqrt ha]
                    rw [Real.log_div ha0 hb0]
                    have hmul := mul_le_mul_of_nonneg_left hlog ha
                    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, hmul, hprod]
                  let H := ∑ x, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2
                  let J := ∑ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2
                  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun x _ => sq_nonneg _)
                  have hJ0 : 0 ≤ J := Finset.sum_nonneg (fun x _ => sq_nonneg _)
                  have hHL : H ≤ L := by
                    calc
                      H ≤ ∑ x, (p x * Real.log (p x / q x) - p x + q x) :=
                        Finset.sum_le_sum (fun x _ => hscalar _ _ (hp x) (hq x) (hs x))
                      _ = ∑ x, p x * Real.log (p x / q x) := by
                        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hq1]
                        ring
                      _ ≤ L := hL
                  have hJ4 : J ≤ 4 := by
                    calc
                      J ≤ ∑ x, 2 * (p x + q x) := by
                        apply Finset.sum_le_sum
                        intro x _
                        nlinarith only [Real.sq_sqrt (hp x), Real.sq_sqrt (hq x),
                          sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x))]
                      _ = 4 := by rw [← Finset.mul_sum, Finset.sum_add_distrib, hp1, hq1]; norm_num
                  have hL0 : 0 ≤ L := hH0.trans hHL
                  let V := ∑ x, |p x - q x|
                  have hV : V ^ 2 ≤ H * J := by
                    have hident : ∀ x, |p x - q x| =
                        |Real.sqrt (p x) - Real.sqrt (q x)| * (Real.sqrt (p x) + Real.sqrt (q x)) := by
                      intro x
                      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
                      congr 1
                      nlinarith only [Real.sq_sqrt (hp x), Real.sq_sqrt (hq x)]
                    dsimp [V, H, J]
                    simp_rw [hident]
                    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                      (fun x => |Real.sqrt (p x) - Real.sqrt (q x)|)
                      (fun x => Real.sqrt (p x) + Real.sqrt (q x))
                  have hVle : V ≤ 2 * Real.sqrt L := by
                    have : H * J ≤ L * 4 := mul_le_mul hHL hJ4 hJ0 hL0
                    nlinarith only [hV, this, Real.sq_sqrt hL0, Real.sqrt_nonneg L]
                  have hfbound : (∑ x, q x * f x) - (∑ x, p x * f x) ≤ B * V := by
                    calc
                      _ = ∑ x, (q x - p x) * f x := by simp only [sub_mul, Finset.sum_sub_distrib]
                      _ ≤ ∑ x, B * |p x - q x| := by
                        apply Finset.sum_le_sum
                        intro x _
                        have hx := neg_le_abs (p x - q x)
                        have hf0 := (hf x).1
                        have hfB := (hf x).2
                        calc
                          (q x - p x) * f x ≤ |p x - q x| * f x :=
                            mul_le_mul_of_nonneg_right (by linarith) hf0
                          _ ≤ |p x - q x| * B := mul_le_mul_of_nonneg_left hfB (abs_nonneg _)
                          _ = B * |p x - q x| := mul_comm _ _
                      _ = B * V := by rw [← Finset.mul_sum]
                  have := mul_le_mul_of_nonneg_left hVle hB
                  nlinarith only [this, hfbound]
                have bernoulliKL : ∀ e : ℝ, 0 ≤ e → e ≤ 1 / 4 →
                    (1 / 2 : ℝ) * Real.log ((1 / 2) / (1 / 2 + e)) +
                      (1 / 2) * Real.log ((1 / 2) / (1 / 2 - e)) ≤ 8 * e ^ 2 := by
                  intro e he he4
                  have ha : 0 < (1 / 2 : ℝ) + e := by linarith
                  have hb : 0 < (1 / 2 : ℝ) - e := by linarith
                  have he2 : e ^ 2 ≤ 1 / 16 := by nlinarith only [he, he4]
                  have hd : 0 < (1 / 4 : ℝ) - e ^ 2 := by linarith
                  have hla := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) ha)
                  have hlb := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hb)
                  calc
                    _ ≤ (1 / 2 : ℝ) * ((1 / 2) / (1 / 2 + e) - 1) +
                        (1 / 2) * ((1 / 2) / (1 / 2 - e) - 1) := by linarith
                    _ = e ^ 2 / (1 / 4 - e ^ 2) := by
                      have hid (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
                          (1 / 2 : ℝ) * ((1 / 2) / a - 1) + (1 / 2) * ((1 / 2) / b - 1) =
                            ((a + b) / 4 - a * b) / (a * b) := by
                        field_simp
                        ring
                      rw [hid _ _ ha.ne' hb.ne']
                      congr 1 <;> ring
                    _ ≤ 8 * e ^ 2 := by
                      apply (div_le_iff₀ hd).2
                      have hm := mul_nonneg (sq_nonneg e) (show 0 ≤ 1 / 16 - e ^ 2 by linarith)
                      nlinarith only [hm, sq_nonneg e]
                have banditAverage : ∀ (X : Type) [Fintype X] (n : ℕ) (p : X → ℝ)
                    (q : Fin K → X → ℝ) (N : Fin K → X → ℝ) (e : ℝ),
                    (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
                    (∀ i x, 0 ≤ q i x) → (∀ i, (∑ x, q i x) = 1) →
                    (∀ i x, p x = 0 ↔ q i x = 0) →
                    (∀ i x, 0 ≤ N i x ∧ N i x ≤ n) →
                    (∀ x, (∑ i, N i x) = n) →
                    (∀ i, (∑ x, p x * Real.log (p x / q i x)) ≤
                      8 * e ^ 2 * (∑ x, p x * N i x)) →
                    0 ≤ e → 128 * e ^ 2 * n ≤ K / 16 →
                    (∑ i, ∑ x, q i x * N i x) ≤ (3 / 4 : ℝ) * K * n := by
                  intro X instX n p q N e hp hp1 hq hq1 hs hN hNsum hKL he heSmall
                  let M : Fin K → ℝ := fun i => ∑ x, p x * N i x
                  have hM0 : ∀ i, 0 ≤ M i := fun i =>
                    Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) (hN i x).1)
                  have hMsum : (∑ i, M i) = n := by
                    dsimp [M]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hNsum]
                    rw [← Finset.sum_mul, hp1, one_mul]
                  let U : ℝ := ∑ i, Real.sqrt (8 * e ^ 2 * M i)
                  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
                  have hU2 : U ^ 2 ≤ (K : ℝ) * (8 * e ^ 2 * n) := by
                    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                      (fun _ : Fin K => (1 : ℝ)) (fun i => Real.sqrt (8 * e ^ 2 * M i))
                    have hsqrt : ∀ i, Real.sqrt (8 * e ^ 2 * M i) ^ 2 = 8 * e ^ 2 * M i :=
                      fun i => Real.sq_sqrt (mul_nonneg (by positivity) (hM0 i))
                    simpa [U, hsqrt, ← Finset.mul_sum, hMsum] using hc
                  have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hK
                  have hnreal : (0 : ℝ) ≤ n := Nat.cast_nonneg _
                  have hUle : U ≤ (K : ℝ) / 16 := by
                    have hm := mul_le_mul_of_nonneg_left heSmall (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
                    nlinarith only [hm, hU2, hU0, hKreal]
                  have hCM : ∀ i, (∑ x, q i x * N i x) ≤ M i + 2 * n * Real.sqrt (8 * e ^ 2 * M i) := by
                    intro i
                    exact changeMeasure X p (q i) (N i) n (8 * e ^ 2 * M i)
                      hp (hq i) (hs i) hp1 (hq1 i) (hN i) (hKL i)
                  calc
                    _ ≤ ∑ i, (M i + 2 * n * Real.sqrt (8 * e ^ 2 * M i)) :=
                      Finset.sum_le_sum (fun i _ => hCM i)
                    _ = n + 2 * n * U := by rw [Finset.sum_add_distrib, hMsum, ← Finset.mul_sum]
                    _ ≤ (3 / 4 : ℝ) * K * n := by
                      have hm := mul_le_mul_of_nonneg_left hUle (show (0 : ℝ) ≤ 2 * n by positivity)
                      have hnK := mul_le_mul_of_nonneg_right hKreal hnreal
                      nlinarith only [hm, hnK]
                let pathP := fun (X : Type) [Fintype X] (n : ℕ) (W : (t : ℕ) → (Fin t → X) → X → ℝ)
                    (a : Fin n → X) =>
                  ∏ t : Fin n, W t (fun s : Fin t => a ⟨s.val, lt_trans s.isLt t.isLt⟩) (a t)
                have pathP_snoc : ∀ (X : Type) [Fintype X] (n : ℕ) (W : (t : ℕ) → (Fin t → X) → X → ℝ)
                    (a : Fin n → X) (i : X),
                    pathP X (n + 1) W (Fin.snoc (α := fun _ => X) a i) = pathP X n W a * W n a i := by
                  intro X instX n W a i
                  dsimp [pathP]
                  rw [Fin.prod_univ_castSucc]
                  congr 1
                  · apply Finset.prod_congr rfl
                    intro t _
                    have hh : (fun s : Fin t.val => Fin.snoc (α := fun _ => X) a i
                        ⟨s.val, lt_trans s.isLt t.castSucc.isLt⟩) =
                        (fun s : Fin t.val => a ⟨s.val, lt_trans s.isLt t.isLt⟩) := by
                      funext s
                      change Fin.snoc (α := fun _ => X) a i (Fin.castSucc ⟨s.val, lt_trans s.isLt t.isLt⟩) = _
                      rw [Fin.snoc_castSucc]
                    simp only [Fin.val_castSucc, Fin.snoc_castSucc, hh]
                  · have hh : (fun s : Fin n => Fin.snoc (α := fun _ => X) a i
                        ⟨s.val, lt_trans s.isLt (Fin.last n).isLt⟩) = a := by
                      funext s
                      change Fin.snoc (α := fun _ => X) a i s.castSucc = a s
                      rw [Fin.snoc_castSucc]
                    simpa only [Fin.val_last, Fin.snoc_last, hh]
                have pathP_normalized : ∀ (X : Type) [Fintype X] (n : ℕ) (W : (t : ℕ) → (Fin t → X) → X → ℝ),
                    (∀ t h, (∑ i, W t h i) = 1) → (∑ a : Fin n → X, pathP X n W a) = 1 := by
                  intro X instX n W hW
                  induction n with
                  | zero => simp [pathP]
                  | succ n ih =>
                    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => X)).sum_comp]
                    rw [Fintype.sum_prod_type]
                    change (∑ i, ∑ a : Fin n → X, pathP X (n + 1) W (Fin.snoc (α := fun _ => X) a i)) = 1
                    simp_rw [pathP_snoc]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hW, mul_one]
                    exact ih
                let pathCost := fun (X : Type) [Fintype X] (n : ℕ)
                    (cost : (t : ℕ) → (Fin t → X) → X → ℝ) (a : Fin n → X) =>
                  ∑ t : Fin n, cost t (fun s : Fin t => a ⟨s.val, lt_trans s.isLt t.isLt⟩) (a t)
                have pathCost_snoc : ∀ (X : Type) [Fintype X] (n : ℕ)
                    (cost : (t : ℕ) → (Fin t → X) → X → ℝ)
                    (a : Fin n → X) (i : X),
                    pathCost X (n + 1) cost (Fin.snoc (α := fun _ => X) a i) = pathCost X n cost a + cost n a i := by
                  intro X instX n cost a i
                  dsimp [pathCost]
                  rw [Fin.sum_univ_castSucc]
                  congr 1
                  · apply Finset.sum_congr rfl
                    intro t _
                    have hh : (fun s : Fin t.val => Fin.snoc (α := fun _ => X) a i
                        ⟨s.val, lt_trans s.isLt t.castSucc.isLt⟩) =
                        (fun s : Fin t.val => a ⟨s.val, lt_trans s.isLt t.isLt⟩) := by
                      funext s
                      change Fin.snoc (α := fun _ => X) a i (Fin.castSucc ⟨s.val, lt_trans s.isLt t.isLt⟩) = _
                      rw [Fin.snoc_castSucc]
                    simp only [Fin.val_castSucc, Fin.snoc_castSucc, hh]
                  · have hh : (fun s : Fin n => Fin.snoc (α := fun _ => X) a i
                        ⟨s.val, lt_trans s.isLt (Fin.last n).isLt⟩) = a := by
                      funext s
                      change Fin.snoc (α := fun _ => X) a i s.castSucc = a s
                      rw [Fin.snoc_castSucc]
                    simpa only [Fin.val_last, Fin.snoc_last, hh]
                have entropyMul : ∀ a b u v : ℝ, (a = 0 ↔ b = 0) → (u = 0 ↔ v = 0) →
                    a * u * Real.log ((a * u) / (b * v)) =
                      u * (a * Real.log (a / b)) + a * (u * Real.log (u / v)) := by
                  intro a b u v hab huv
                  by_cases ha : a = 0
                  · simp [ha]
                  by_cases hu : u = 0
                  · simp [hu]
                  have hb : b ≠ 0 := fun hb => ha (hab.mpr hb)
                  have hv : v ≠ 0 := fun hv => hu (huv.mpr hv)
                  rw [mul_div_mul_comm, Real.log_mul (div_ne_zero ha hb) (div_ne_zero hu hv)]
                  ring
                have pathP_support : ∀ (X : Type) [Fintype X] (n : ℕ)
                    (W V : (t : ℕ) → (Fin t → X) → X → ℝ),
                    (∀ t h i, W t h i = 0 ↔ V t h i = 0) →
                    ∀ a, pathP X n W a = 0 ↔ pathP X n V a = 0 := by
                  intro X instX n W V hWV a
                  dsimp [pathP]
                  simp only [Finset.prod_eq_zero_iff]
                  constructor
                  · rintro ⟨t, ht, hz⟩
                    exact ⟨t, ht, (hWV _ _ _).mp hz⟩
                  · rintro ⟨t, ht, hz⟩
                    exact ⟨t, ht, (hWV _ _ _).mpr hz⟩
                have pathKL : ∀ (X : Type) [Fintype X] (n : ℕ)
                    (W V cost : (t : ℕ) → (Fin t → X) → X → ℝ),
                    (∀ t h i, 0 ≤ W t h i) →
                    (∀ t h, (∑ i, W t h i) = 1) →
                    (∀ t h i, W t h i = 0 ↔ V t h i = 0) →
                    (∀ t h, (∑ i, W t h i * Real.log (W t h i / V t h i)) ≤
                      ∑ i, W t h i * cost t h i) →
                    (∑ a, pathP X n W a * Real.log (pathP X n W a / pathP X n V a)) ≤
                      ∑ a, pathP X n W a * pathCost X n cost a := by
                  intro X instX n W V cost hW0 hW hWV hc
                  have hP0 : ∀ m a, 0 ≤ pathP X m W a := by
                    intro m a
                    exact Finset.prod_nonneg (fun t _ => hW0 _ _ _)
                  induction n with
                  | zero => simp [pathP, pathCost]
                  | succ n ih =>
                    have hleft : (∑ a, pathP X (n + 1) W a *
                        Real.log (pathP X (n + 1) W a / pathP X (n + 1) V a)) =
                        (∑ a, pathP X n W a * Real.log (pathP X n W a / pathP X n V a)) +
                        ∑ a, pathP X n W a * ∑ i, W n a i * Real.log (W n a i / V n a i) := by
                      rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => X)).sum_comp,
                        Fintype.sum_prod_type]
                      change (∑ i, ∑ a, pathP X (n + 1) W (Fin.snoc (α := fun _ => X) a i) *
                        Real.log (pathP X (n + 1) W (Fin.snoc (α := fun _ => X) a i) /
                          pathP X (n + 1) V (Fin.snoc (α := fun _ => X) a i))) = _
                      simp_rw [pathP_snoc]
                      rw [Finset.sum_comm]
                      simp_rw [entropyMul _ _ _ _ (pathP_support X n W V hWV _) (hWV n _ _),
                        Finset.sum_add_distrib, ← Finset.sum_mul, hW, one_mul, ← Finset.mul_sum]
                    have hright : (∑ a, pathP X (n + 1) W a * pathCost X (n + 1) cost a) =
                        (∑ a, pathP X n W a * pathCost X n cost a) +
                        ∑ a, pathP X n W a * ∑ i, W n a i * cost n a i := by
                      rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => X)).sum_comp,
                        Fintype.sum_prod_type]
                      change (∑ i, ∑ a, pathP X (n + 1) W (Fin.snoc (α := fun _ => X) a i) *
                        pathCost X (n + 1) cost (Fin.snoc (α := fun _ => X) a i)) = _
                      simp_rw [pathP_snoc, pathCost_snoc]
                      rw [Finset.sum_comm]
                      have hterm : ∀ a, (∑ i, (pathP X n W a * W n a i) *
                          (pathCost X n cost a + cost n a i)) =
                          pathP X n W a * pathCost X n cost a +
                            pathP X n W a * ∑ i, W n a i * cost n a i := by
                        intro a
                        simp_rw [mul_add, Finset.sum_add_distrib]
                        have hfirst : (∑ i, pathP X n W a * W n a i * pathCost X n cost a) =
                            pathP X n W a * pathCost X n cost a := by
                          rw [← Finset.sum_mul, ← Finset.mul_sum, hW]
                          ring
                        rw [hfirst]
                        congr 1
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro i _
                        ring
                      simp_rw [hterm]
                      rw [Finset.sum_add_distrib]
                    rw [hleft, hright]
                    exact add_le_add ih (Finset.sum_le_sum (fun a _ =>
                      mul_le_mul_of_nonneg_left (hc n a) (hP0 n a)))
                have pathP_prefix : ∀ (X : Type) [Fintype X] (n u : ℕ) (hu : u ≤ n)
                    (W : (t : ℕ) → (Fin t → X) → X → ℝ) (f : (Fin u → X) → ℝ),
                    (∀ t h, (∑ i, W t h i) = 1) →
                    (∑ a : Fin n → X, pathP X n W a * f (fun s => a (Fin.castLE hu s))) =
                      ∑ a : Fin u → X, pathP X u W a * f a := by
                  intro X instX n
                  induction n with
                  | zero =>
                    intro u hu W f hW
                    have : u = 0 := by omega
                    subst u
                    simp
                  | succ n ih =>
                    intro u hu W f hW
                    by_cases hun : u = n + 1
                    · subst u
                      simp
                    have hu' : u ≤ n := by omega
                    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => X)).sum_comp, Fintype.sum_prod_type]
                    change (∑ i, ∑ a : Fin n → X, pathP X (n + 1) W (Fin.snoc (α := fun _ => X) a i) *
                      f (fun s => Fin.snoc (α := fun _ => X) a i (Fin.castLE hu s))) = _
                    have hpre : ∀ (a : Fin n → X) (i : X),
                        (fun s : Fin u => Fin.snoc (α := fun _ => X) a i (Fin.castLE hu s)) =
                          (fun s => a (Fin.castLE hu' s)) := by
                      intro a i
                      funext s
                      change Fin.snoc (α := fun _ => X) a i (Fin.castSucc (Fin.castLE hu' s)) = _
                      exact Fin.snoc_castSucc _ _ _
                    simp_rw [pathP_snoc, hpre]
                    rw [Finset.sum_comm]
                    have hterm : ∀ a : Fin n → X,
                        (∑ i, (pathP X n W a * W n a i) * f (fun s => a (Fin.castLE hu' s))) =
                          pathP X n W a * f (fun s => a (Fin.castLE hu' s)) := by
                      intro a
                      rw [← Finset.sum_mul, ← Finset.mul_sum, hW]
                      ring
                    simp_rw [hterm]
                    exact ih u hu' W f hW
                have pathCost_step : ∀ (X : Type) [Fintype X] (n : ℕ)
                    (W cost : (t : ℕ) → (Fin t → X) → X → ℝ),
                    (∀ t h, (∑ i, W t h i) = 1) →
                    (∑ a, pathP X (n + 1) W a * pathCost X (n + 1) cost a) =
                      (∑ a, pathP X n W a * pathCost X n cost a) +
                        ∑ a, pathP X n W a * ∑ i, W n a i * cost n a i := by
                  intro X instX n W cost hW
                  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => X)).sum_comp,
                    Fintype.sum_prod_type]
                  change (∑ i, ∑ a, pathP X (n + 1) W (Fin.snoc a i) *
                    pathCost X (n + 1) cost (Fin.snoc a i)) = _
                  simp_rw [pathP_snoc, pathCost_snoc]
                  rw [Finset.sum_comm]
                  have hterm : ∀ a, (∑ i, (pathP X n W a * W n a i) *
                      (pathCost X n cost a + cost n a i)) =
                      pathP X n W a * pathCost X n cost a +
                        pathP X n W a * ∑ i, W n a i * cost n a i := by
                    intro a
                    simp_rw [mul_add, Finset.sum_add_distrib]
                    have hfirst : (∑ i, pathP X n W a * W n a i * pathCost X n cost a) =
                        pathP X n W a * pathCost X n cost a := by
                      rw [← Finset.sum_mul, ← Finset.mul_sum, hW]
                      ring
                    rw [hfirst]
                    congr 1
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro i _
                    ring
                  simp_rw [hterm]
                  rw [Finset.sum_add_distrib]
                have pathCost_expect_eq : ∀ (X : Type) [Fintype X] (n : ℕ)
                    (W c d : (t : ℕ) → (Fin t → X) → X → ℝ),
                    (∀ t h, (∑ i, W t h i) = 1) →
                    (∀ t h, (∑ i, W t h i * c t h i) = ∑ i, W t h i * d t h i) →
                    (∑ a, pathP X n W a * pathCost X n c a) =
                      ∑ a, pathP X n W a * pathCost X n d a := by
                  intro X instX n W c d hW hcd
                  induction n with
                  | zero => simp [pathCost]
                  | succ n ih => rw [pathCost_step X n W c hW, pathCost_step X n W d hW, ih]; simp_rw [hcd]
                have hlamC : lam ≤ C := by
                  simpa [lam, maxAcyclicNumber] using Fintype.card_le_of_injective v hvinj
                have hlam0 : 0 < lam := by omega
                have hvtype : ∀ i j : Fin lam, j < i → ¬ G (v i) (v j) := hvac
                refine ⟨lam * K, by positivity, ?_⟩
                intro T hT
                have hK0 : 0 < K := by omega
                have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
                let n := T / lam
                have hnK : K ≤ n := (Nat.le_div_iff_mul_le hlam0).2 (by simpa [Nat.mul_comm] using hT)
                have hn0 : 0 < n := lt_of_lt_of_le hK0 hnK
                have hnT : n * lam ≤ T := Nat.div_mul_le_self T lam
                have hTn : T < (n + 1) * lam := by
                  exact (Nat.div_lt_iff_lt_mul hlam0).1 (Nat.lt_succ_self n)
                let block : Fin T → Fin lam := fun t =>
                  ⟨lam - 1 - min (t.val / n) (lam - 1),
                    lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hlam0 (by decide))⟩
                let ctx : Fin T → Fin C := fun t => v (block t)
                have hblock_antitone : ∀ s t : Fin T, s ≤ t → block t ≤ block s := by
                  intro s t hst
                  have hdiv : s.val / n ≤ t.val / n := Nat.div_le_div_right (show s.val ≤ t.val from hst)
                  have hmin := min_le_min_right (lam - 1) hdiv
                  change lam - 1 - min (t.val / n) (lam - 1) ≤
                    lam - 1 - min (s.val / n) (lam - 1)
                  omega
                have hno_earlier_feedback : ∀ s t : Fin T, block t < block s → ¬ G (ctx s) (ctx t) := by
                  intro s t hst
                  exact hvtype (block s) (block t) hst
                have hblock_full : ∀ b : Fin lam, ∃ emb : Fin n → Fin T,
                    Function.Injective emb ∧ (∀ u, block (emb u) = b) ∧
                      ∀ u, (emb u).val = (lam - 1 - b.val) * n + u.val := by
                  intro b
                  let q := lam - 1 - b.val
                  have hq : q < lam := by dsimp [q]; omega
                  have hqn : q * n + n ≤ T := by
                    calc
                      q * n + n = (q + 1) * n := by ring
                      _ ≤ lam * n := Nat.mul_le_mul_right n hq
                      _ ≤ T := by simpa [Nat.mul_comm] using hnT
                  refine ⟨fun u => ⟨q * n + u.val, by omega⟩, ?_, ?_, fun _ => rfl⟩
                  · intro a b hab
                    apply Fin.ext
                    have := congrArg Fin.val hab
                    dsimp at this
                    omega
                  · intro u
                    apply Fin.ext
                    have hdiv : (q * n + u.val) / n = q := by
                      rw [Nat.mul_comm q n, Nat.mul_add_div hn0, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
                    change lam - 1 - min ((q * n + u.val) / n) (lam - 1) = b.val
                    rw [hdiv, min_eq_left (by omega)]
                    dsimp [q]
                    omega
                refine ⟨ctx, ?_⟩
                intro A hA hAm
                change ((t : ℕ) → (Fin t → Obs K C) → Fin C → Fin K → ℝ) at A
                have hHistMeas : ∀ (a : Fin T → Fin K) (t : Fin T),
                    Measurable (fun r : Fin T → Fin K → Fin C → ℝ =>
                      hist (fun _ => G) r (fun s => (ctx s, a s)) t) := by
                  intro a t
                  apply measurable_pi_lambda
                  intro s
                  dsimp [hist]
                  apply Measurable.prodMk measurable_const
                  apply Measurable.prodMk measurable_const
                  apply measurable_pi_lambda
                  intro c
                  dsimp [feedback]
                  split_ifs <;> fun_prop
                have hAlgMeas : Measurable (fixedAlgReward (fun _ => G) ctx A) := by
                  unfold fixedAlgReward
                  apply Finset.measurable_sum
                  intro a _
                  apply Measurable.mul
                  · apply Finset.measurable_prod
                    intro t _
                    exact (hAm t (ctx t) (a t)).comp (hHistMeas a t)
                  · apply Finset.measurable_sum
                    intro t _
                    fun_prop
                let bit : Bool → ℝ := fun b => if b then 1 else 0
                let μB : ℝ → Measure Bool := fun p =>
                  ENNReal.ofReal (1 - p) • Measure.dirac false + ENNReal.ofReal p • Measure.dirac true
                have hμBprob : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → IsProbabilityMeasure (μB p) := by
                  intro p hp0 hp1
                  refine ⟨?_⟩
                  dsimp [μB]
                  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
                    smul_eq_mul, mul_one]
                  rw [← ENNReal.ofReal_add (by linarith) hp0]
                  simp
                have hμBmap : ∀ p : ℝ, Measure.map bit (μB p) =
                    ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac 1 := by
                  intro p
                  dsimp [μB]
                  rw [Measure.map_add _ _ (by fun_prop), Measure.map_smul, Measure.map_smul,
                    Measure.map_dirac, Measure.map_dirac]
                  rfl
                have hμBmass : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ b : Bool,
                    (μB p).real {b} = if b then p else 1 - p := by
                  intro p hp0 hp1 b
                  cases b <;>
                    simp [μB, Measure.real_def, Measure.add_apply, ENNReal.toReal_ofReal hp0,
                      ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith)]
                have binaryIntegral : ∀ (m : Fin K → Fin C → ℝ),
                    (∀ i c, 0 ≤ m i c ∧ m i c ≤ 1) →
                    ∀ S : StochInstance K C, S.IsCoordinateIndependent →
                    (∀ i c, S.F i c = ENNReal.ofReal (1 - m i c) • Measure.dirac 0 +
                      ENNReal.ofReal (m i c) • Measure.dirac 1) →
                    (∫ r, fixedAlgReward (fun _ => G) ctx A r ∂S.tableLaw T) =
                      ∑ b : Fin T → Fin K → Fin C → Bool,
                        (∏ t : Fin T, ∏ i : Fin K, ∏ c : Fin C, if b t i c then m i c else 1 - m i c) *
                          fixedAlgReward (fun _ => G) ctx A (fun t i c => bit (b t i c)) := by
                  intro m hm S hS hSF
                  letI : ∀ i c, IsProbabilityMeasure (μB (m i c)) := fun i c =>
                    hμBprob (m i c) (hm i c).1 (hm i c).2
                  let rowB : Measure (Fin K → Fin C → Bool) :=
                    Measure.pi (fun i => Measure.pi (fun c => μB (m i c)))
                  let tabB : Measure (Fin T → Fin K → Fin C → Bool) := Measure.pi (fun _ => rowB)
                  let rowBit : (Fin K → Fin C → Bool) → Fin K → Fin C → ℝ :=
                    fun b i c => bit (b i c)
                  let tabBit : (Fin T → Fin K → Fin C → Bool) → Fin T → Fin K → Fin C → ℝ :=
                    fun b t i c => bit (b t i c)
                  have hmrow : Measurable rowBit := by fun_prop
                  have hmtab : Measurable tabBit := by fun_prop
                  have hrow : ∀ t, Measure.map rowBit rowB = S.roundLaw t := by
                    intro t
                    rw [hS t]
                    dsimp [rowBit, rowB]
                    letI : ∀ i c, IsProbabilityMeasure (Measure.map bit (μB (m i c))) :=
                      fun i c => Measure.isProbabilityMeasure_map (by fun_prop)
                    letI : ∀ i, IsProbabilityMeasure
                        (Measure.map (fun b : Fin C → Bool => fun c => bit (b c))
                          (Measure.pi (fun c => μB (m i c)))) :=
                      fun i => Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
                    rw [Measure.pi_map_pi
                      (f := fun (_ : Fin K) (b : Fin C → Bool) c => bit (b c))
                      (fun _ => (measurable_of_finite _).aemeasurable)]
                    congr 1
                    funext i
                    rw [Measure.pi_map_pi (f := fun (_ : Fin C) (b : Bool) => bit b)
                      (fun _ => (measurable_of_finite _).aemeasurable)]
                    congr 1
                    funext c
                    rw [hμBmap, hSF]
                  have htable : Measure.map tabBit tabB = S.tableLaw T := by
                    letI : IsProbabilityMeasure rowB := inferInstance
                    letI : IsProbabilityMeasure (Measure.map rowBit rowB) :=
                      Measure.isProbabilityMeasure_map hmrow.aemeasurable
                    dsimp [tabB, tabBit, StochInstance.tableLaw]
                    change Measure.map (fun b t => rowBit (b t)) (Measure.pi (fun _ : Fin T => rowB)) = _
                    rw [Measure.pi_map_pi (fun _ => hmrow.aemeasurable)]
                    congr 1
                    funext t
                    exact hrow t
                  rw [← htable, integral_map hmtab.aemeasurable hAlgMeas.aestronglyMeasurable]
                  rw [integral_fintype Integrable.of_finite]
                  apply Finset.sum_congr rfl
                  intro b _
                  congr 1
                  dsimp [Measure.real, tabB, rowB]
                  simp_rw [Measure.pi_singleton, ENNReal.toReal_prod]
                  congr 1
                  funext t
                  congr 1
                  funext i
                  congr 1
                  funext c
                  exact hμBmass (m i c) (hm i c).1 (hm i c).2 (b t i c)
                let coin : ℝ → Prop → Bool → ℝ := fun p visible b =>
                  if visible then (if b then p else 1 - p) else (if b then 0 else 1)
                have coin_nonneg : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ visible b, 0 ≤ coin p visible b := by
                  intro p hp0 hp1 visible b
                  cases b <;> by_cases h : visible <;> simp [coin, h] <;> linarith
                have coin_sum : ∀ p : ℝ, ∀ visible : Prop, (∑ b : Bool, coin p visible b) = 1 := by
                  intro p visible
                  by_cases h : visible <;> simp [coin, h, Fintype.sum_bool]
                have coin_support : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
                    ∀ visible b, coin p visible b = 0 ↔ coin q visible b = 0 := by
                  intro p q hp0 hp1 hq0 hq1 visible b
                  cases b <;> by_cases h : visible <;> simp [coin, h] <;> constructor <;> intro he <;> linarith
                let ctxN : ℕ → Fin C := fun t => if ht : t < T then ctx ⟨t, ht⟩ else ⟨0, hC⟩
                let record := fun (t : ℕ) (o : Fin t → Fin K × (Fin C → Bool)) (s : Fin t) =>
                  (ctxN s, (o s).1, fun c => bit ((o s).2 c))
                let W := fun (m : Fin K → Fin C → ℝ) (t : ℕ)
                    (o : Fin t → Fin K × (Fin C → Bool)) (x : Fin K × (Fin C → Bool)) =>
                  A t (record t o) (ctxN t) x.1 *
                    ∏ c : Fin C, coin (m x.1 c) (G (ctxN t) c) (x.2 c)
                have W_nonneg : ∀ m : Fin K → Fin C → ℝ,
                    (∀ i c, 0 ≤ m i c ∧ m i c ≤ 1) → ∀ t o x, 0 ≤ W m t o x := by
                  intro m hm t o x
                  exact mul_nonneg (hA.1 _ _ _ _) (Finset.prod_nonneg (fun c _ =>
                    coin_nonneg _ (hm x.1 c).1 (hm x.1 c).2 _ _))
                have W_normalized : ∀ m : Fin K → Fin C → ℝ, ∀ t o, (∑ x, W m t o x) = 1 := by
                  intro m t o
                  dsimp [W]
                  rw [Fintype.sum_prod_type]
                  simp_rw [← Finset.mul_sum, ← Fintype.prod_sum, coin_sum]
                  simpa using hA.2 t (record t o) (ctxN t)
                have W_support : ∀ m m' : Fin K → Fin C → ℝ,
                    (∀ i c, 0 < m i c ∧ m i c < 1) →
                    (∀ i c, 0 < m' i c ∧ m' i c < 1) →
                    ∀ t o x, W m t o x = 0 ↔ W m' t o x = 0 := by
                  intro m m' hm hm' t o x
                  have hprod : (∏ c, coin (m x.1 c) (G (ctxN t) c) (x.2 c)) = 0 ↔
                      (∏ c, coin (m' x.1 c) (G (ctxN t) c) (x.2 c)) = 0 := by
                    simp only [Finset.prod_eq_zero_iff]
                    constructor
                    · rintro ⟨c, hc, hz⟩
                      exact ⟨c, hc, (coin_support _ _ (hm x.1 c).1 (hm x.1 c).2
                        (hm' x.1 c).1 (hm' x.1 c).2 _ _).mp hz⟩
                    · rintro ⟨c, hc, hz⟩
                      exact ⟨c, hc, (coin_support _ _ (hm x.1 c).1 (hm x.1 c).2
                        (hm' x.1 c).1 (hm' x.1 c).2 _ _).mpr hz⟩
                  simpa only [W, mul_eq_zero, hprod]
                have maskedIntegral : ∀ (m : Fin K → Fin C → ℝ),
                    (∀ i c, 0 ≤ m i c ∧ m i c ≤ 1) →
                    ∀ (a : Fin T → Fin K) (F : (Fin T → Fin C → Bool) → ℝ),
                    (∑ b : Fin T → Fin K → Fin C → Bool,
                      (∏ t, ∏ i, ∏ c, if b t i c then m i c else 1 - m i c) *
                        F (fun t c => if G (ctx t) c then b t (a t) c else false)) =
                    ∑ z : Fin T → Fin C → Bool,
                      (∏ t, ∏ c, coin (m (a t) c) (G (ctx t) c) (z t c)) * F z := by
                  intro m hm a F
                  haveI : ∀ i c, IsProbabilityMeasure (μB (m i c)) := fun i c =>
                    hμBprob _ (hm i c).1 (hm i c).2
                  let rowB : Measure (Fin K → Fin C → Bool) := Measure.pi (fun i => Measure.pi (fun c => μB (m i c)))
                  let tabB : Measure (Fin T → Fin K → Fin C → Bool) := Measure.pi (fun _ => rowB)
                  let ν : Fin T → Fin C → Measure Bool := fun t c =>
                    if G (ctx t) c then μB (m (a t) c) else Measure.dirac false
                  haveI : ∀ t c, IsProbabilityMeasure (ν t c) := by
                    intro t c
                    dsimp [ν]
                    split_ifs <;> infer_instance
                  let obsB : Measure (Fin T → Fin C → Bool) := Measure.pi (fun t => Measure.pi (ν t))
                  let mask : Fin T → (Fin C → Bool) → Fin C → Bool := fun t z c =>
                    if G (ctx t) c then z c else false
                  let obs : (Fin T → Fin K → Fin C → Bool) → Fin T → Fin C → Bool :=
                    fun b t => mask t (b t (a t))
                  have hrow : ∀ t, Measure.map (fun b : Fin K → Fin C → Bool => mask t (b (a t))) rowB =
                      Measure.pi (ν t) := by
                    intro t
                    have heval := (measurePreserving_eval (fun i => Measure.pi (fun c => μB (m i c))) (a t)).map_eq
                    rw [show (fun b : Fin K → Fin C → Bool => mask t (b (a t))) =
                      (mask t) ∘ (fun b => b (a t)) from rfl,
                      ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _), heval]
                    haveI : ∀ c, IsProbabilityMeasure
                        (Measure.map (fun b : Bool => if G (ctx t) c then b else false) (μB (m (a t) c))) :=
                      fun c => Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
                    change Measure.map (fun z c => (if G (ctx t) c then z c else false))
                      (Measure.pi (fun c => μB (m (a t) c))) = _
                    rw [Measure.pi_map_pi
                      (f := fun c (b : Bool) => if G (ctx t) c then b else false)
                      (fun _ => (measurable_of_finite _).aemeasurable)]
                    congr 1
                    funext c
                    dsimp [ν]
                    by_cases h : G (ctx t) c
                    · simp [h]
                    · simp only [if_neg h]
                      rw [Measure.map_const, measure_univ, one_smul]
                  have hmap : Measure.map obs tabB = obsB := by
                    haveI : ∀ t, IsProbabilityMeasure
                        (Measure.map (fun b : Fin K → Fin C → Bool => mask t (b (a t))) rowB) :=
                      fun t => Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
                    dsimp [obs, tabB, obsB]
                    rw [Measure.pi_map_pi
                      (f := fun t (b : Fin K → Fin C → Bool) => mask t (b (a t)))
                      (fun _ => (measurable_of_finite _).aemeasurable)]
                    simp_rw [hrow]
                  have hmassB : ∀ b, tabB.real {b} =
                      ∏ t, ∏ i, ∏ c, if b t i c then m i c else 1 - m i c := by
                    intro b
                    dsimp [Measure.real, tabB, rowB]
                    simp_rw [Measure.pi_singleton, ENNReal.toReal_prod]
                    congr 1
                    funext t
                    congr 1
                    funext i
                    congr 1
                    funext c
                    exact hμBmass _ (hm i c).1 (hm i c).2 _
                  have hmassO : ∀ z, obsB.real {z} =
                      ∏ t, ∏ c, coin (m (a t) c) (G (ctx t) c) (z t c) := by
                    intro z
                    dsimp [Measure.real, obsB]
                    simp_rw [Measure.pi_singleton, ENNReal.toReal_prod]
                    congr 1
                    funext t
                    congr 1
                    funext c
                    by_cases h : G (ctx t) c
                    · simpa only [ν, if_pos h, coin, Measure.real_def] using hμBmass _ (hm (a t) c).1 (hm (a t) c).2 (z t c)
                    · cases hz : z t c <;> simp [ν, h, coin, hz]
                  calc
                    _ = ∫ b, F (obs b) ∂tabB := by
                      rw [integral_fintype Integrable.of_finite]
                      simp only [hmassB, smul_eq_mul]
                      rfl
                    _ = ∫ z, F z ∂obsB := by
                      rw [← hmap, integral_map_of_stronglyMeasurable (measurable_of_finite _)
                        (measurable_of_finite F).stronglyMeasurable]
                    _ = _ := by
                      rw [integral_fintype Integrable.of_finite]
                      simp only [hmassO, smul_eq_mul]
                let recT := fun (a : Fin T → Fin K) (z : Fin T → Fin C → Bool) (t : Fin T)
                    (s : Fin t) =>
                  let u : Fin T := ⟨s.val, lt_trans s.isLt t.isLt⟩
                  (ctx u, a u, fun c => bit (z u c))
                let playP := fun (a : Fin T → Fin K) (z : Fin T → Fin C → Bool) =>
                  ∏ t : Fin T, A t (recT a z t) (ctx t) (a t)
                have hist_mask : ∀ (a : Fin T → Fin K) (b : Fin T → Fin K → Fin C → Bool) (t : Fin T),
                    hist (fun _ => G) (fun t i c => bit (b t i c)) (fun s => (ctx s, a s)) t =
                      recT a (fun t c => if G (ctx t) c then b t (a t) c else false) t := by
                  intro a b t
                  funext s
                  dsimp [hist, recT, Fin.castLE]
                  congr 2
                  funext c
                  simp only [feedback]
                  split_ifs <;> simp [bit]
                have reward_mask : ∀ (a : Fin T → Fin K) (b : Fin T → Fin K → Fin C → Bool),
                    (∑ t : Fin T, bit (b t (a t) (ctx t))) =
                      ∑ t : Fin T, bit (if G (ctx t) (ctx t) then b t (a t) (ctx t) else false) := by
                  intro a b
                  simp only [if_pos (hG _)]
                have algMasked : ∀ (m : Fin K → Fin C → ℝ),
                    (∀ i c, 0 ≤ m i c ∧ m i c ≤ 1) →
                    ∀ S : StochInstance K C, S.IsCoordinateIndependent →
                    (∀ i c, S.F i c = ENNReal.ofReal (1 - m i c) • Measure.dirac 0 +
                      ENNReal.ofReal (m i c) • Measure.dirac 1) →
                    (∫ r, fixedAlgReward (fun _ => G) ctx A r ∂S.tableLaw T) =
                      ∑ a : Fin T → Fin K, ∑ z : Fin T → Fin C → Bool,
                        (∏ t, ∏ c, coin (m (a t) c) (G (ctx t) c) (z t c)) *
                          (playP a z * ∑ t, bit (z t (ctx t))) := by
                  intro m hm S hS hSF
                  rw [binaryIntegral m hm S hS hSF]
                  unfold fixedAlgReward
                  conv_lhs =>
                    arg 2
                    ext b
                    rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro a _
                  have hterm : ∀ b : Fin T → Fin K → Fin C → Bool,
                      (∏ t : Fin T, A t (hist (fun _ => G) (fun t i c => bit (b t i c))
                        (fun s => (ctx s, a s)) t) (ctx t) (a t)) *
                          (∑ t, bit (b t (a t) (ctx t))) =
                      playP a (fun t c => if G (ctx t) c then b t (a t) c else false) *
                        ∑ t, bit (if G (ctx t) (ctx t) then b t (a t) (ctx t) else false) := by
                    intro b
                    simp only [hist_mask, playP, if_pos (hG _)]
                  simp_rw [hterm]
                  exact maskedIntegral m hm a (fun z => playP a z * ∑ t, bit (z t (ctx t)))
                have algPath : ∀ (m : Fin K → Fin C → ℝ),
                    (∀ i c, 0 ≤ m i c ∧ m i c ≤ 1) →
                    ∀ S : StochInstance K C, S.IsCoordinateIndependent →
                    (∀ i c, S.F i c = ENNReal.ofReal (1 - m i c) • Measure.dirac 0 +
                      ENNReal.ofReal (m i c) • Measure.dirac 1) →
                    (∫ r, fixedAlgReward (fun _ => G) ctx A r ∂S.tableLaw T) =
                      ∑ o : Fin T → Fin K × (Fin C → Bool),
                        pathP (Fin K × (Fin C → Bool)) T (W m) o * ∑ t, bit ((o t).2 (ctx t)) := by
                  intro m hm S hS hSF
                  rw [algMasked m hm S hS hSF]
                  let e : ((Fin T → Fin K) × (Fin T → Fin C → Bool)) ≃
                      (Fin T → Fin K × (Fin C → Bool)) :=
                    { toFun := fun x t => (x.1 t, x.2 t)
                      invFun := fun o => (fun t => (o t).1, fun t => (o t).2)
                      left_inv := by intro x; rfl
                      right_inv := by intro o; rfl }
                  rw [← e.sum_comp, Fintype.sum_prod_type]
                  apply Finset.sum_congr rfl
                  intro a _
                  apply Finset.sum_congr rfl
                  intro z _
                  have hrec : ∀ t : Fin T, record t
                      (fun s : Fin t => (a ⟨s.val, lt_trans s.isLt t.isLt⟩,
                        z ⟨s.val, lt_trans s.isLt t.isLt⟩)) = recT a z t := by
                    intro t
                    funext s
                    dsimp [record, recT]
                    congr 2
                    dsimp [ctxN]
                    rw [dif_pos (lt_trans s.isLt t.isLt)]
                  have hctx : ∀ t : Fin T, ctxN t = ctx t := by
                    intro t
                    simp only [ctxN, dif_pos t.isLt]
                  change _ = (∏ t : Fin T, A t
                      (record t (fun s : Fin t => (a ⟨s.val, lt_trans s.isLt t.isLt⟩,
                        z ⟨s.val, lt_trans s.isLt t.isLt⟩))) (ctxN t) (a t) *
                          ∏ c, coin (m (a t) c) (G (ctxN t) c) (z t c)) * ∑ t, bit (z t (ctx t))
                  simp_rw [hrec, hctx]
                  rw [Finset.prod_mul_distrib]
                  dsimp [playP]
                  ring
                have coin_moment : ∀ (p : Fin C → ℝ) (visible : Fin C → Prop) (c₀ : Fin C),
                    visible c₀ →
                    (∑ z : Fin C → Bool, (∏ c, coin (p c) (visible c) (z c)) * bit (z c₀)) = p c₀ := by
                  intro p visible c₀ hc₀
                  have hterm : ∀ z : Fin C → Bool,
                      (∏ c, coin (p c) (visible c) (z c)) * bit (z c₀) =
                        ∏ c, coin (p c) (visible c) (z c) * (if c = c₀ then bit (z c) else 1) := by
                    intro z
                    rw [Finset.prod_mul_distrib]
                    simp
                  simp_rw [hterm]
                  rw [← Fintype.prod_sum (fun (c : Fin C) (b : Bool) =>
                    coin (p c) (visible c) b * (if c = c₀ then bit b else 1))]
                  have hcoord : ∀ c : Fin C,
                      (∑ b : Bool, coin (p c) (visible c) b * (if c = c₀ then bit b else 1)) =
                        if c = c₀ then p c₀ else 1 := by
                    intro c
                    by_cases h : c = c₀
                    · subst c
                      simp [coin, hc₀, bit, Fintype.sum_bool]
                    · simp only [if_neg h, mul_one]
                      exact coin_sum _ _
                  simp_rw [hcoord]
                  simp
                have W_moment : ∀ (m : Fin K → Fin C → ℝ), ∀ t o,
                    (∑ x, W m t o x * bit (x.2 (ctxN t))) =
                      ∑ x, W m t o x * m x.1 (ctxN t) := by
                  intro m t o
                  dsimp [W]
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                  apply Finset.sum_congr rfl
                  intro i _
                  simp_rw [mul_assoc, ← Finset.mul_sum]
                  rw [coin_moment _ _ _ (hG _), ← Finset.sum_mul,
                    ← Fintype.prod_sum (fun (c : Fin C) (b : Bool) => coin (m i c) (G (ctxN t) c) b)]
                  simp only [coin_sum, Finset.prod_const_one, one_mul]
                have productKL : ∀ (p q : Fin C → Bool → ℝ) (L : Fin C → ℝ),
                    (∀ c b, 0 ≤ p c b) → (∀ c, (∑ b, p c b) = 1) →
                    (∀ c b, p c b = 0 ↔ q c b = 0) →
                    (∀ c, (∑ b, p c b * Real.log (p c b / q c b)) ≤ L c) →
                    (∑ z : Fin C → Bool, (∏ c, p c (z c)) *
                      Real.log ((∏ c, p c (z c)) / (∏ c, q c (z c)))) ≤ ∑ c, L c := by
                  intro p q L hp hpn hs hKL
                  let lift := fun (r : Fin C → Bool → ℝ) (t : ℕ) =>
                    if ht : t < C then r ⟨t, ht⟩ else fun _ : Bool => (1 / 2 : ℝ)
                  let lc := fun t : ℕ => if ht : t < C then L ⟨t, ht⟩ else 0
                  have hln : ∀ t, (∑ b, lift p t b) = 1 := by
                    intro t
                    dsimp [lift]
                    split_ifs with ht
                    · exact hpn _
                    · norm_num [Fintype.sum_bool]
                  have hres := pathKL Bool C (fun t _ => lift p t) (fun t _ => lift q t)
                    (fun t _ _ => lc t)
                    (by intro t h b; dsimp [lift]; split_ifs; exact hp _ _; norm_num)
                    (fun t _ => hln t)
                    (by intro t h b; dsimp [lift]; split_ifs; exact hs _ _; rfl)
                    (by
                      intro t h
                      rw [← Finset.sum_mul, hln, one_mul]
                      dsimp [lift, lc]
                      split_ifs with ht
                      · exact hKL _
                      · norm_num)
                  have hP : ∀ z : Fin C → Bool,
                      pathP Bool C (fun t _ => lift p t) z = ∏ c, p c (z c) := by
                    intro z
                    dsimp [pathP]
                    apply Finset.prod_congr rfl
                    intro c _
                    dsimp [lift]
                    simp only [dif_pos c.isLt, if_pos c.isLt]
                  have hQ : ∀ z : Fin C → Bool,
                      pathP Bool C (fun t _ => lift q t) z = ∏ c, q c (z c) := by
                    intro z
                    dsimp [pathP]
                    apply Finset.prod_congr rfl
                    intro c _
                    dsimp [lift]
                    simp only [dif_pos c.isLt, if_pos c.isLt]
                  have hcost : ∀ z : Fin C → Bool,
                      pathCost Bool C (fun t _ _ => lc t) z = ∑ c, L c := by
                    intro z
                    dsimp [pathCost]
                    apply Finset.sum_congr rfl
                    intro c _
                    dsimp [lc]
                    simp only [dif_pos c.isLt, if_pos c.isLt]
                  simp_rw [hP, hQ, hcost] at hres
                  have hnorm : (∑ z : Fin C → Bool, ∏ c, p c (z c)) = 1 := by
                    rw [← Fintype.prod_sum]
                    simp only [hpn, Finset.prod_const_one]
                  rwa [← Finset.sum_mul, hnorm, one_mul] at hres
                let e : ℝ := Real.sqrt ((K : ℝ) / n) / 64
                have hnreal : (0 : ℝ) < n := by exact_mod_cast hn0
                have hKreal : (0 : ℝ) < K := by exact_mod_cast hK0
                have hel : 0 < e := by dsimp [e]; positivity
                have he64 : e ≤ 1 / 64 := by
                  have hkn : (K : ℝ) / n ≤ 1 := (div_le_one hnreal).2 (by exact_mod_cast hnK)
                  have hs : Real.sqrt ((K : ℝ) / n) ≤ 1 := by
                    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ K / n by positivity),
                      Real.sqrt_nonneg ((K : ℝ) / n), hkn]
                  dsimp [e]
                  linarith only [hs]
                have he2 : e ^ 2 * n = (K : ℝ) / 4096 := by
                  dsimp [e]
                  rw [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ K / n by positivity)]
                  field_simp
                  <;> ring
                have heSmall : 128 * e ^ 2 * n ≤ (K : ℝ) / 16 := by
                  nlinarith only [he2, hKreal]
                have hnum : (1 / 1000 : ℝ) * Real.sqrt ((lam : ℝ) * K * T) ≤ e * n * lam / 4 := by
                  have hlreal : (0 : ℝ) < lam := by exact_mod_cast hlam0
                  have hcast : (T : ℝ) < ((n : ℝ) + 1) * lam := by exact_mod_cast hTn
                  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
                  have hnl : (lam : ℝ) ≤ n * lam := by nlinarith only [hn1, hlreal]
                  have hTbound : (T : ℝ) ≤ 2 * n * lam := by nlinarith only [hcast, hnl]
                  have harg : (lam : ℝ) * K * T ≤ 2 * (lam : ℝ) ^ 2 * K * n := by
                    have hm := mul_le_mul_of_nonneg_left hTbound
                      (show (0 : ℝ) ≤ (lam : ℝ) * K by positivity)
                    nlinarith only [hm]
                  have hsq : (e * n * lam / 4) ^ 2 = (lam : ℝ) ^ 2 * K * n / 65536 := by
                    have hh := congrArg (fun x : ℝ => x * n * (lam : ℝ) ^ 2 / 16) he2
                    nlinarith only [hh]
                  have hy0 : 0 ≤ e * n * lam / 4 := by positivity
                  have harg0 : (0 : ℝ) ≤ (lam : ℝ) * K * T := by positivity
                  have hp0 : (0 : ℝ) ≤ (lam : ℝ) ^ 2 * K * n := by positivity
                  nlinarith only [harg, hsq, Real.sq_sqrt harg0,
                    Real.sqrt_nonneg ((lam : ℝ) * K * T), hy0, hp0]
                have selfEntropy : ∀ x : ℝ, x * Real.log (x / x) = 0 := by
                  intro x
                  by_cases hx : x = 0 <;> simp [hx]
                have W_KL : ∀ (m m' : Fin K → Fin C → ℝ) (i₀ : Fin K) (c₀ : Fin C),
                    (∀ i c, 0 < m i c ∧ m i c < 1) →
                    (∀ i c, 0 < m' i c ∧ m' i c < 1) →
                    (∀ i c, i ≠ i₀ ∨ c ≠ c₀ → m i c = m' i c) →
                    m i₀ c₀ = 1 / 2 → m' i₀ c₀ = 1 / 2 + e →
                    ∀ t o,
                    (∑ x, W m t o x * Real.log (W m t o x / W m' t o x)) ≤
                      ∑ x, W m t o x * (if x.1 = i₀ ∧ G (ctxN t) c₀ then 8 * e ^ 2 else 0) := by
                  intro m m' i₀ c₀ hm hm' hsame hm0 hm0' t o
                  let L : Fin K → ℝ := fun i => if i = i₀ ∧ G (ctxN t) c₀ then 8 * e ^ 2 else 0
                  have hvecsup : ∀ i (z : Fin C → Bool),
                      (∏ c, coin (m i c) (G (ctxN t) c) (z c)) = 0 ↔
                        (∏ c, coin (m' i c) (G (ctxN t) c) (z c)) = 0 := by
                    intro i z
                    simp only [Finset.prod_eq_zero_iff]
                    constructor
                    · rintro ⟨c, hc, hz⟩
                      exact ⟨c, hc, (coin_support _ _ (hm i c).1 (hm i c).2
                        (hm' i c).1 (hm' i c).2 _ _).mp hz⟩
                    · rintro ⟨c, hc, hz⟩
                      exact ⟨c, hc, (coin_support _ _ (hm i c).1 (hm i c).2
                        (hm' i c).1 (hm' i c).2 _ _).mpr hz⟩
                  have hvec : ∀ i,
                      (∑ z : Fin C → Bool, (∏ c, coin (m i c) (G (ctxN t) c) (z c)) *
                        Real.log ((∏ c, coin (m i c) (G (ctxN t) c) (z c)) /
                          (∏ c, coin (m' i c) (G (ctxN t) c) (z c)))) ≤ L i := by
                    intro i
                    have hcoord : ∀ c : Fin C,
                        (∑ b : Bool, coin (m i c) (G (ctxN t) c) b *
                          Real.log (coin (m i c) (G (ctxN t) c) b /
                            coin (m' i c) (G (ctxN t) c) b)) ≤ if c = c₀ then L i else 0 := by
                      intro c
                      by_cases hi : i = i₀
                      · subst i
                        by_cases hc : c = c₀
                        · subst c
                          by_cases hg : G (ctxN t) c₀
                          · have hkl := bernoulliKL e hel.le (by linarith only [he64])
                            have hsub : 1 - (1 / 2 + e) = (1 / 2 : ℝ) - e := by ring
                            simpa only [coin, if_pos hg, hm0, hm0', Fintype.sum_bool, Bool.true_eq,
                              if_true, Bool.false_eq_true, if_false, L, and_self, if_pos rfl, true_and,
                              if_pos hg, hsub, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using hkl
                          · simp only [coin, if_neg hg, Fintype.sum_bool, Bool.true_eq,
                              if_true, Bool.false_eq_true, if_false, zero_mul, one_div, Real.log_one,
                              mul_zero, add_zero, L, and_true, true_and, if_neg hg, if_pos rfl]
                            norm_num
                        · have heq := hsame i₀ c (Or.inr hc)
                          simp only [heq, selfEntropy, Finset.sum_const_zero, if_neg hc]
                          exact le_rfl
                      · have heq := hsame i c (Or.inl hi)
                        simp only [heq, selfEntropy, Finset.sum_const_zero, L, hi, false_and, if_false]
                        split_ifs <;> rfl
                    have hres := productKL
                      (fun c b => coin (m i c) (G (ctxN t) c) b)
                      (fun c b => coin (m' i c) (G (ctxN t) c) b)
                      (fun c => if c = c₀ then L i else 0)
                      (fun c b => coin_nonneg _ (hm i c).1.le (hm i c).2.le _ _)
                      (fun c => coin_sum _ _)
                      (fun c b => coin_support _ _ (hm i c).1 (hm i c).2 (hm' i c).1 (hm' i c).2 _ _)
                      hcoord
                    simpa only [Finset.sum_ite_eq', Finset.mem_univ, if_true] using hres
                  have hnorm : ∀ i, (∑ z : Fin C → Bool, ∏ c, coin (m i c) (G (ctxN t) c) (z c)) = 1 := by
                    intro i
                    rw [← Fintype.prod_sum]
                    simp only [coin_sum, Finset.prod_const_one]
                  have hent : ∀ i (z : Fin C → Bool),
                      W m t o (i, z) * Real.log (W m t o (i, z) / W m' t o (i, z)) =
                        A t (record t o) (ctxN t) i *
                          ((∏ c, coin (m i c) (G (ctxN t) c) (z c)) *
                            Real.log ((∏ c, coin (m i c) (G (ctxN t) c) (z c)) /
                              (∏ c, coin (m' i c) (G (ctxN t) c) (z c)))) := by
                    intro i z
                    dsimp [W]
                    rw [entropyMul _ _ _ _ Iff.rfl (hvecsup i z), selfEntropy, mul_zero, zero_add]
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                  simp_rw [hent, ← Finset.mul_sum]
                  calc
                    _ ≤ ∑ i, A t (record t o) (ctxN t) i * L i :=
                      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hvec i) (hA.1 _ _ _ _))
                    _ = _ := by
                      apply Finset.sum_congr rfl
                      intro i _
                      change A t (record t o) (ctxN t) i * L i =
                        ∑ z : Fin C → Bool, (A t (record t o) (ctxN t) i *
                          ∏ c, coin (m i c) (G (ctxN t) c) (z c)) * L i
                      have hsum : (∑ z : Fin C → Bool, A t (record t o) (ctxN t) i *
                          ∏ c, coin (m i c) (G (ctxN t) c) (z c)) = A t (record t o) (ctxN t) i := by
                        rw [← Finset.mul_sum, hnorm, mul_one]
                      calc
                        _ = (∑ z : Fin C → Bool, A t (record t o) (ctxN t) i *
                            ∏ c, coin (m i c) (G (ctxN t) c) (z c)) * L i :=
                          congrArg (fun x : ℝ => x * L i) hsum.symm
                        _ = _ := Finset.sum_mul _ _ _
                let means : (Fin lam → Fin K) → Fin K → Fin C → ℝ := fun θ i c =>
                  if ∃ b : Fin lam, v b = c ∧ θ b = i then 1 / 2 + e else 1 / 2
                have means_bounds : ∀ θ i c, 0 ≤ means θ i c ∧ means θ i c ≤ 1 := by
                  intro θ i c
                  dsimp [means]
                  split_ifs <;> constructor <;> linarith only [hel, he64]
                have means_strict : ∀ θ i c, 0 < means θ i c ∧ means θ i c < 1 := by
                  intro θ i c
                  dsimp [means]
                  split_ifs <;> constructor <;> linarith only [hel, he64]
                have means_active : ∀ θ (b : Fin lam) i,
                    means θ i (v b) = if i = θ b then 1 / 2 + e else 1 / 2 := by
                  intro θ b i
                  have hiff : (∃ j : Fin lam, v j = v b ∧ θ j = i) ↔ i = θ b := by
                    constructor
                    · rintro ⟨j, hj, hi⟩
                      have : j = b := hvinj hj
                      subst j
                      exact hi.symm
                    · intro hi
                      exact ⟨b, rfl, hi.symm⟩
                  simp only [means, hiff]
                choose S hSind hSmean hSF using fun θ : Fin lam → Fin K => mkS (means θ) (means_bounds θ)
                choose emb hembinj hemb hembval using hblock_full
                let N := fun (b : Fin lam) (i : Fin K) (o : Fin T → Fin K × (Fin C → Bool)) =>
                  ∑ u : Fin n, if (o (emb b u)).1 = i then (1 : ℝ) else 0
                let good := fun (θ : Fin lam → Fin K) (b : Fin lam) (i : Fin K) =>
                  ∑ o : Fin T → Fin K × (Fin C → Bool), pathP (Fin K × (Fin C → Bool)) T (W (means θ)) o * N b i o
                have regretPath : ∀ θ : Fin lam → Fin K,
                    fixedStochRegret (fun _ => G) ctx (S θ) A =
                      ∑ o : Fin T → Fin K × (Fin C → Bool),
                        pathP (Fin K × (Fin C → Bool)) T (W (means θ)) o *
                          ∑ t : Fin T, if (o t).1 = θ (block t) then 0 else e := by
                  intro θ
                  have hctx : ∀ t : Fin T, ctxN t = ctx t := by
                    intro t
                    simp only [ctxN, dif_pos t.isLt]
                  have hreplace := pathCost_expect_eq (Fin K × (Fin C → Bool)) T (W (means θ))
                    (fun t _ x => bit (x.2 (ctxN t))) (fun t _ x => means θ x.1 (ctxN t))
                    (W_normalized _) (W_moment _)
                  dsimp [pathCost] at hreplace
                  simp_rw [hctx] at hreplace
                  have hbest : ∀ t : Fin T, Finset.univ.sup' Finset.univ_nonempty
                      (fun i => (S θ).mean i (ctx t)) = 1 / 2 + e := by
                    intro t
                    apply le_antisymm
                    · apply (Finset.sup'_le_iff Finset.univ_nonempty _).2
                      intro i _
                      rw [hSmean]
                      change means θ i (v (block t)) ≤ _
                      rw [means_active]
                      split_ifs <;> linarith only [hel]
                    · have hle := Finset.le_sup' (f := fun i => (S θ).mean i (ctx t))
                        (Finset.mem_univ (θ (block t)))
                      rw [hSmean] at hle
                      have hact := means_active θ (block t) (θ (block t))
                      simp only [if_pos rfl] at hact
                      change means θ (θ (block t)) (v (block t)) ≤ _ at hle
                      rwa [hact] at hle
                  have hnorm := pathP_normalized (Fin K × (Fin C → Bool)) T (W (means θ)) (W_normalized _)
                  unfold fixedStochRegret
                  rw [algPath (means θ) (means_bounds θ) (S θ) (hSind θ) (hSF θ)]
                  simp_rw [hbest]
                  rw [hreplace]
                  calc
                    _ = ∑ o, pathP (Fin K × (Fin C → Bool)) T (W (means θ)) o *
                        ∑ t : Fin T, (1 / 2 + e - means θ (o t).1 (ctx t)) := by
                      simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
                      rw [← Finset.sum_mul, hnorm, one_mul]
                    _ = _ := by
                      apply Finset.sum_congr rfl
                      intro o _
                      congr 1
                      apply Finset.sum_congr rfl
                      intro t _
                      change (1 / 2 + e - means θ (o t).1 (v (block t))) = _
                      rw [means_active]
                      split_ifs <;> ring
                have regretLower : ∀ θ : Fin lam → Fin K,
                    e * ∑ b : Fin lam, ((n : ℝ) - good θ b (θ b)) ≤
                      fixedStochRegret (fun _ => G) ctx (S θ) A := by
                  intro θ
                  let E : Fin lam × Fin n → Fin T := fun x => emb x.1 x.2
                  have hEinj : Function.Injective E := by
                    intro x y hxy
                    have hb : x.1 = y.1 := by
                      have := congrArg block hxy
                      simpa only [E, hemb] using this
                    apply Prod.ext hb
                    apply hembinj x.1
                    simpa only [E, ← hb] using hxy
                  have hsubset : ∀ o : Fin T → Fin K × (Fin C → Bool),
                      (∑ b : Fin lam, ∑ u : Fin n,
                        if (o (emb b u)).1 = θ b then (0 : ℝ) else e) ≤
                        ∑ t : Fin T, if (o t).1 = θ (block t) then 0 else e := by
                    intro o
                    let f : Fin T → ℝ := fun t => if (o t).1 = θ (block t) then 0 else e
                    have hf : ∀ t, 0 ≤ f t := by intro t; dsimp [f]; split_ifs <;> positivity
                    calc
                      _ = ∑ x : Fin lam × Fin n, f (E x) := by
                        rw [Fintype.sum_prod_type]
                        simp only [f, E, hemb]
                      _ = ∑ t ∈ Finset.univ.image E, f t := by
                        rw [Finset.sum_image]
                        exact fun a _ b _ h => hEinj h
                      _ ≤ ∑ t : Fin T, f t := Finset.sum_le_sum_of_subset_of_nonneg
                        (Finset.subset_univ _) (fun t _ _ => hf t)
                  have hpoint : ∀ o : Fin T → Fin K × (Fin C → Bool),
                      (∑ b : Fin lam, ∑ u : Fin n, if (o (emb b u)).1 = θ b then (0 : ℝ) else e) =
                        e * ∑ b : Fin lam, ((n : ℝ) - N b (θ b) o) := by
                    intro o
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro b _
                    dsimp [N]
                    rw [mul_sub, Finset.mul_sum]
                    have heach : ∀ u : Fin n,
                        (if (o (emb b u)).1 = θ b then (0 : ℝ) else e) =
                          e - e * (if (o (emb b u)).1 = θ b then 1 else 0) := by
                      intro u
                      split_ifs <;> ring
                    simp_rw [heach, Finset.sum_sub_distrib]
                    simp [mul_comm]
                  rw [regretPath θ]
                  calc
                    _ = ∑ o : Fin T → Fin K × (Fin C → Bool),
                        pathP (Fin K × (Fin C → Bool)) T (W (means θ)) o *
                          (∑ b : Fin lam, ∑ u : Fin n, if (o (emb b u)).1 = θ b then 0 else e) := by
                      have hbEq : ∀ b : Fin lam, (n : ℝ) - good θ b (θ b) =
                          ∑ o : Fin T → Fin K × (Fin C → Bool),
                            pathP (Fin K × (Fin C → Bool)) T (W (means θ)) o * ((n : ℝ) - N b (θ b) o) := by
                        intro b
                        dsimp [good]
                        simp_rw [mul_sub, Finset.sum_sub_distrib]
                        rw [← Finset.sum_mul, pathP_normalized _ _ _ (W_normalized _), one_mul]
                      simp_rw [hbEq, hpoint]
                      rw [Finset.sum_comm, Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro o _
                      rw [← Finset.mul_sum]
                      ring
                    _ ≤ _ := Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (hsubset o)
                      (Finset.prod_nonneg (fun t _ => W_nonneg _ (means_bounds θ) _ _ _)))
                have blockAvg : ∀ (b : Fin lam) (θ : Fin lam → Fin K),
                    (∑ i : Fin K, good (Function.update θ b i) b i) ≤ (3 / 4 : ℝ) * K * n := by
                  intro b θ
                  let q := lam - 1 - b.val
                  let H := q * n + n
                  have hq : q < lam := by dsimp [q]; omega
                  have hHT : H ≤ T := by
                    calc
                      H = (q + 1) * n := by dsimp [H]; ring
                      _ ≤ lam * n := Nat.mul_le_mul_right n hq
                      _ ≤ T := by simpa only [Nat.mul_comm] using hnT
                  let ep : Fin n → Fin H := fun u => ⟨q * n + u.val, by dsimp [H]; omega⟩
                  have hep : ∀ u, Fin.castLE hHT (ep u) = emb b u := by
                    intro u
                    apply Fin.ext
                    exact (hembval b u).symm
                  let NP := fun (i : Fin K) (o : Fin H → Fin K × (Fin C → Bool)) =>
                    ∑ u : Fin n, if (o (ep u)).1 = i then (1 : ℝ) else 0
                  have hgood : ∀ θ' i, good θ' b i =
                      ∑ o : Fin H → Fin K × (Fin C → Bool),
                        pathP (Fin K × (Fin C → Bool)) H (W (means θ')) o * NP i o := by
                    intro θ' i
                    dsimp [good]
                    rw [← pathP_prefix (Fin K × (Fin C → Bool)) T H hHT (W (means θ'))
                      (NP i) (W_normalized _)]
                    apply Finset.sum_congr rfl
                    intro o _
                    congr 1
                    dsimp [N, NP]
                    simp only [hep]
                  have hupother : ∀ (i j : Fin K) (c : Fin C), c ≠ v b →
                      means (Function.update θ b i) j c = means θ j c := by
                    intro i j c hc
                    dsimp [means]
                    congr 1
                    apply propext
                    constructor
                    · rintro ⟨a, ha, hj⟩
                      have hab : a ≠ b := by intro h; subst a; exact hc ha.symm
                      rw [Function.update_of_ne hab] at hj
                      exact ⟨a, ha, hj⟩
                    · rintro ⟨a, ha, hj⟩
                      have hab : a ≠ b := by intro h; subst a; exact hc ha.symm
                      exact ⟨a, ha, by rwa [Function.update_of_ne hab]⟩
                  let base : Fin K → Fin C → ℝ := fun i c => if c = v b then 1 / 2 else means θ i c
                  have hbstrict : ∀ i c, 0 < base i c ∧ base i c < 1 := by
                    intro i c
                    dsimp [base]
                    split_ifs
                    · norm_num
                    · exact means_strict θ i c
                  have hsame : ∀ i j c, j ≠ i ∨ c ≠ v b → base j c = means (Function.update θ b i) j c := by
                    intro i j c hjc
                    by_cases hc : c = v b
                    · subst c
                      have hji : j ≠ i := hjc.resolve_right (not_not.mpr rfl)
                      simp only [base, if_pos rfl, means_active, Function.update_self, if_neg hji]
                    · simp only [base, if_neg hc, hupother i j c hc]
                  have hctx : ∀ t : Fin H, ctxN t = ctx (Fin.castLE hHT t) := by
                    intro t
                    dsimp [ctxN]
                    rw [dif_pos (lt_of_lt_of_le t.isLt hHT)] <;> congr 1
                  have hdiv : ∀ t : Fin H, t.val / n ≤ q := by
                    intro t
                    have ht : t.val < (q + 1) * n := by simpa [H, Nat.add_mul] using t.isLt
                    have := (Nat.div_lt_iff_lt_mul hn0).2 ht
                    omega
                  have hbmin : ∀ t : Fin H, min (t.val / n) (lam - 1) = t.val / n := by
                    intro t
                    exact min_eq_left (by have := hdiv t; dsimp [q] at this; omega)
                  have hprior : ∀ t : Fin H, t.val < q * n → ¬ G (ctxN t) (v b) := by
                    intro t ht
                    rw [hctx]
                    have hdt : t.val / n < q := (Nat.div_lt_iff_lt_mul hn0).2 ht
                    have hbt : b < block (Fin.castLE hHT t) := by
                      change b.val < lam - 1 - min (t.val / n) (lam - 1)
                      rw [hbmin t]
                      dsimp [q] at hdt
                      omega
                    exact hvtype _ _ hbt
                  have hcurrent : ∀ t : Fin H, q * n ≤ t.val → ctxN t = v b := by
                    intro t ht
                    rw [hctx]
                    have hdt : q ≤ t.val / n := (Nat.le_div_iff_mul_le hn0).2 ht
                    have heq : t.val / n = q := by have := hdiv t; omega
                    change v (block (Fin.castLE hHT t)) = v b
                    congr 1
                    apply Fin.ext
                    change lam - 1 - min (t.val / n) (lam - 1) = b.val
                    rw [hbmin t, heq]
                    dsimp [q]
                    omega
                  have hcost : ∀ i (o : Fin H → Fin K × (Fin C → Bool)),
                      pathCost (Fin K × (Fin C → Bool)) H
                        (fun t _ x => if x.1 = i ∧ G (ctxN t) (v b) then 8 * e ^ 2 else 0) o =
                          8 * e ^ 2 * NP i o := by
                    intro i o
                    dsimp [pathCost, H]
                    rw [Fin.sum_univ_add]
                    simp only [Fin.val_castAdd, Fin.val_natAdd]
                    have hfirst : (∑ t : Fin (q * n),
                        if (o (Fin.castAdd n t)).1 = i ∧ G (ctxN t) (v b) then 8 * e ^ 2 else 0) = 0 := by
                      apply Finset.sum_eq_zero
                      intro t _
                      have hno := hprior (Fin.castAdd n t) t.isLt
                      simp only [Fin.val_castAdd] at hno
                      simp only [hno, and_false, if_false]
                    rw [hfirst, zero_add]
                    dsimp [NP]
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro u _
                    have hcur := hcurrent (Fin.natAdd (q * n) u) (by simp)
                    have hge : G (ctxN (q * n + u.val)) (v b) := by
                      change G (ctxN (Fin.natAdd (q * n) u)) (v b)
                      rw [hcur]
                      exact hG _
                    have hepu : Fin.natAdd (q * n) u = ep u := by apply Fin.ext; rfl
                    simp only [Fin.val_natAdd, hge, and_true, hepu]
                    split_ifs <;> ring
                  have hkl : ∀ i,
                      (∑ o : Fin H → Fin K × (Fin C → Bool), pathP (Fin K × (Fin C → Bool)) H (W base) o *
                        Real.log (pathP (Fin K × (Fin C → Bool)) H (W base) o /
                          pathP (Fin K × (Fin C → Bool)) H (W (means (Function.update θ b i))) o)) ≤
                        8 * e ^ 2 * ∑ o, pathP (Fin K × (Fin C → Bool)) H (W base) o * NP i o := by
                    intro i
                    have hstep := W_KL base (means (Function.update θ b i)) i (v b)
                      hbstrict (means_strict _) (hsame i) (by simp [base])
                      (by simp only [means_active, Function.update_self, if_pos rfl, if_true])
                    have hp := pathKL (Fin K × (Fin C → Bool)) H (W base) (W (means (Function.update θ b i)))
                      (fun t _ x => if x.1 = i ∧ G (ctxN t) (v b) then 8 * e ^ 2 else 0)
                      (W_nonneg base (fun i c => ⟨(hbstrict i c).1.le, (hbstrict i c).2.le⟩))
                      (W_normalized _) (W_support _ _ hbstrict (means_strict _)) hstep
                    simp_rw [hcost] at hp
                    calc
                      _ ≤ ∑ o : Fin H → Fin K × (Fin C → Bool),
                          pathP (Fin K × (Fin C → Bool)) H (W base) o * (8 * e ^ 2 * NP i o) := hp
                      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro o _; ring
                  simp_rw [hgood]
                  apply banditAverage (Fin H → Fin K × (Fin C → Bool)) n
                    (pathP (Fin K × (Fin C → Bool)) H (W base))
                    (fun i => pathP (Fin K × (Fin C → Bool)) H (W (means (Function.update θ b i)))) NP e
                  · intro o
                    exact Finset.prod_nonneg (fun t _ => W_nonneg base
                      (fun i c => ⟨(hbstrict i c).1.le, (hbstrict i c).2.le⟩) _ _ _)
                  · exact pathP_normalized _ _ _ (W_normalized _)
                  · intro i o
                    exact Finset.prod_nonneg (fun t _ => W_nonneg _ (means_bounds _) _ _ _)
                  · intro i
                    exact pathP_normalized _ _ _ (W_normalized _)
                  · intro i o
                    exact pathP_support _ _ _ _ (W_support _ _ hbstrict (means_strict _)) o
                  · intro i o
                    constructor
                    · exact Finset.sum_nonneg (fun u _ => by split_ifs <;> norm_num)
                    · calc
                        _ ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun u _ => by split_ifs <;> norm_num)
                        _ = n := by simp
                  · intro o
                    dsimp [NP]
                    rw [Finset.sum_comm]
                    simp
                  · exact hkl
                  · exact hel.le
                  · exact heSmall
                have updateAverage : ∀ (b : Fin lam) (f : (Fin lam → Fin K) → ℝ),
                    (∑ θ : Fin lam → Fin K, ∑ i : Fin K, f (Function.update θ b i)) =
                      (K : ℝ) * ∑ θ : Fin lam → Fin K, f θ := by
                  intro b f
                  let swap : ((Fin lam → Fin K) × Fin K) ≃ ((Fin lam → Fin K) × Fin K) :=
                    { toFun := fun x => (Function.update x.1 b x.2, x.1 b)
                      invFun := fun x => (Function.update x.1 b x.2, x.1 b)
                      left_inv := by
                        rintro ⟨θ, i⟩
                        apply Prod.ext
                        · funext j
                          by_cases hj : j = b
                          · subst j; simp
                          · simp [Function.update_of_ne hj]
                        · simp
                      right_inv := by
                        rintro ⟨θ, i⟩
                        apply Prod.ext
                        · funext j
                          by_cases hj : j = b
                          · subst j; simp
                          · simp [Function.update_of_ne hj]
                        · simp }
                  have hs := swap.sum_comp (fun x => f x.1)
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
                  simpa only [swap, Equiv.coe_fn_mk, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] using hs
                have blockSum : ∀ b : Fin lam,
                    (∑ θ : Fin lam → Fin K, good θ b (θ b)) ≤
                      (3 / 4 : ℝ) * n * Fintype.card (Fin lam → Fin K) := by
                  intro b
                  have hs := Finset.sum_le_sum (fun (θ : Fin lam → Fin K) (_ : θ ∈ Finset.univ) => blockAvg b θ)
                  have hid := updateAverage b (fun θ => good θ b (θ b))
                  simp only [Function.update_self] at hid
                  rw [hid] at hs
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
                  apply (mul_le_mul_iff_right₀ hKreal).mp
                  calc
                    _ ≤ (Fintype.card (Fin lam → Fin K) : ℝ) * ((3 / 4 : ℝ) * K * n) := hs
                    _ = _ := by ring
                have hard : ∃ θ : Fin lam → Fin K,
                    e * n * lam / 4 ≤ fixedStochRegret (fun _ => G) ctx (S θ) A := by
                  have hsum := Finset.sum_le_sum (fun (b : Fin lam) (_ : b ∈ Finset.univ) => blockSum b)
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
                  have hid : (∑ θ : Fin lam → Fin K, ∑ b : Fin lam, ((n : ℝ) - good θ b (θ b))) =
                      (Fintype.card (Fin lam → Fin K) : ℝ) * lam * n -
                        ∑ b : Fin lam, ∑ θ : Fin lam → Fin K, good θ b (θ b) := by
                    rw [Finset.sum_comm]
                    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
                      nsmul_eq_mul]
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    ring
                  have hlow : (Fintype.card (Fin lam → Fin K) : ℝ) * lam * n / 4 ≤
                      ∑ θ : Fin lam → Fin K, ∑ b : Fin lam, ((n : ℝ) - good θ b (θ b)) := by
                    rw [hid]
                    nlinarith only [hsum]
                  have hmul := mul_le_mul_of_nonneg_left hlow hel.le
                  have hreg := Finset.sum_le_sum
                    (fun (θ : Fin lam → Fin K) (_ : θ ∈ Finset.univ) => regretLower θ)
                  rw [← Finset.mul_sum] at hreg
                  have havg : (Fintype.card (Fin lam → Fin K) : ℝ) * (e * n * lam / 4) ≤
                      ∑ θ : Fin lam → Fin K, fixedStochRegret (fun _ => G) ctx (S θ) A := by
                    nlinarith only [hmul, hreg]
                  by_contra h
                  have hall : ∀ θ : Fin lam → Fin K,
                      fixedStochRegret (fun _ => G) ctx (S θ) A < e * n * lam / 4 := by
                    intro θ
                    exact lt_of_not_ge (fun hθ => h ⟨θ, hθ⟩)
                  have hlt := Finset.sum_lt_sum
                    (fun (θ : Fin lam → Fin K) (_ : θ ∈ Finset.univ) => (hall θ).le)
                    ⟨fun _ => (0 : Fin K), Finset.mem_univ _, hall _⟩
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
                  linarith only [havg, hlt]
                obtain ⟨θ, hθ⟩ := hard
                exact ⟨S θ, hSind θ, hnum.trans hθ⟩
            )
