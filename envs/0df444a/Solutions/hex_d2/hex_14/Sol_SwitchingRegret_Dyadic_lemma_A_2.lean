-- Prove2me | solution 1 for SwitchingRegret.Dyadic.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:01:27.410055+00:00
-- url     : https://prove2.me/submissions/73856d31-9720-4c46-936e-c4352b57dff0

import Theorems.hex_4b.hex_60.Thm_SwitchingRegret_Dyadic_lemma_A_1
import Theorems.hex_55.hex_e4.Thm_SwitchingRegret_Dyadic_lemma_A_3
import Theorems.hex_8b.hex_40.Thm_SwitchingRegret_Dyadic_lemma_A_4
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants
import Theorems.hex_2f.hex_11.Thm_SwitchingRegret_Dyadic_dyadic_counts
import Theorems.hex_bc.hex_f9.Thm_SwitchingRegret_Dyadic_constants_facts

open MeasureTheory

namespace SwitchingRegret.Dyadic.A2

open SwitchingRegret.Dyadic

instance A2_uniform01_prob : IsProbabilityMeasure uniform01 := by
  constructor
  unfold uniform01
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num

lemma A2_termJ (obs qa pa r m x : ℝ) (hobs0 : 0 ≤ obs) (hobs1 : obs ≤ 1) (hqa0 : 0 ≤ qa)
    (hqa1 : qa ≤ 1) (hpa : 0 < pa) (hr : 0 < r) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hx : 0 ≤ x) :
    -((x - m * qa) * (obs / (pa + r))) +
        r / 2 * ((1 - m) * (qa * (obs / (pa + r))) ^ 2 + x * (obs / (pa + r)) ^ 2)
      ≤ obs * (m * qa - x) / pa +
        r * (x / (pa * (pa + r)) + ((1 - m) * qa + x) / (2 * (pa + r) ^ 2)) := by
  have hs : 0 < pa + r := by linarith
  have key : (obs * (m * qa - x) / pa +
        r * (x / (pa * (pa + r)) + ((1 - m) * qa + x) / (2 * (pa + r) ^ 2))) -
      (-((x - m * qa) * (obs / (pa + r))) +
        r / 2 * ((1 - m) * (qa * (obs / (pa + r))) ^ 2 + x * (obs / (pa + r)) ^ 2)) =
      obs * m * qa * r / (pa * (pa + r)) + r * x * (1 - obs) / (pa * (pa + r)) +
        r / 2 * (((1 - m) * qa * (1 - qa * obs ^ 2) + x * (1 - obs ^ 2)) / (pa + r) ^ 2) := by
    field_simp
    ring
  have h1 : 0 ≤ obs * m * qa * r / (pa * (pa + r)) := by positivity
  have h2 : 0 ≤ r * x * (1 - obs) / (pa * (pa + r)) := by
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (mul_nonneg hr.le hx) (by linarith)
  have h3 : 0 ≤ r / 2 * (((1 - m) * qa * (1 - qa * obs ^ 2) + x * (1 - obs ^ 2)) / (pa + r) ^ 2) := by
    apply mul_nonneg (by positivity)
    apply div_nonneg _ (by positivity)
    have : obs ^ 2 ≤ 1 := by nlinarith
    have : qa * obs ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ (1 - m) * qa := mul_nonneg (by linarith) hqa0
    nlinarith
  linarith

lemma A2_round_sum {ι : Type*} (A : Finset ι) (m x r : ι → ℝ) (obs qa pa α : ℝ)
    (hobs0 : 0 ≤ obs) (hobs1 : obs ≤ 1) (hqa0 : 0 ≤ qa) (hqa1 : qa ≤ 1) (hpa : 0 < pa)
    (hr : ∀ J ∈ A, 0 < r J) (hm0 : ∀ J ∈ A, 0 ≤ m J) (hm1 : ∀ J ∈ A, m J ≤ 1)
    (hx : ∀ J ∈ A, 0 ≤ x J) (hα : 0 ≤ α)
    (hpa_eq : pa = (1 - α * ∑ J ∈ A, m J) * qa + α * ∑ J ∈ A, x J) :
    α * ∑ J ∈ A, (-((x J - m J * qa) * (obs / (pa + r J))) +
        r J / 2 * ((1 - m J) * (qa * (obs / (pa + r J))) ^ 2 + x J * (obs / (pa + r J)) ^ 2))
      ≤ obs * (qa / pa - 1) +
        α * ∑ J ∈ A, r J * (x J / (pa * (pa + r J)) + ((1 - m J) * qa + x J) / (2 * (pa + r J) ^ 2)) := by
  have hcs : obs * (qa / pa - 1) = α * ∑ J ∈ A, obs * (m J * qa - x J) / pa := by
    have h1 : qa - pa = α * ∑ J ∈ A, (m J * qa - x J) := by
      rw [hpa_eq, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    have h2 : obs * (qa / pa - 1) = obs * (qa - pa) / pa := by field_simp
    rw [h2, h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun J _ => by ring
  rw [hcs, ← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hα
  apply Finset.sum_le_sum
  intro J hJ
  exact A2_termJ obs qa pa (r J) (m J) (x J) hobs0 hobs1 hqa0 hqa1 hpa (hr J hJ) (hm0 J hJ)
    (hm1 J hJ) (hx J hJ)

variable {K T : ℕ}

lemma A2_choose_p [NeZero K] (s : State K T) (t : ℕ) (xi : EpochSeed T) :
    (choose s t xi).p = if (choose s t xi).main then (choose s t xi).state.q else fun i =>
      (1 - alpha T * ∑ J ∈ (choose s t xi).state.active, mass ((choose s t xi).state.x J)) *
        (choose s t xi).state.q i +
      alpha T * ∑ J ∈ (choose s t xi).state.active, (choose s t xi).state.x J i := rfl

lemma A2_cont_eq [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (t : ℕ) :
    cont ell j tau xi t = choose (stateAfter ell (fun _ => xi) false tau j (t - 1)) t xi := rfl

lemma A2_dot_centered (c : Choice K T) (obs : ℝ) (J : Dyad T) (v : Vec K) :
    dot v (centered c obs J) =
      (v c.arm - mass v * c.state.q c.arm) * (obs / (c.p c.arm + c.state.rates J)) := by
  have hq : dot c.state.q (estimate c obs J) =
      c.state.q c.arm * (obs / (c.p c.arm + c.state.rates J)) := by
    unfold dot estimate
    simp [mul_ite]
  unfold centered
  rw [hq]
  unfold dot mass
  rw [show (∑ i, v i * (estimate c obs J i -
        c.state.q c.arm * (obs / (c.p c.arm + c.state.rates J)))) =
      ∑ i, v i * estimate c obs J i -
        (∑ i, v i) * (c.state.q c.arm * (obs / (c.p c.arm + c.state.rates J))) by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1; ext; ring]
  unfold estimate
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The per-round second-order summand of `omdSecondOrder`. -/
noncomputable def A2_so (c : Choice K T) (obs : ℝ) (J : Dyad T) : ℝ :=
  let est := estimate c obs J
  let y : Option (Fin K) → ℝ := fun a => match a with
    | none => dot c.state.q est
    | some i => est i
  ∑ a, complete (c.state.x J) a * (y a) ^ 2

lemma A2_so_eq (c : Choice K T) (obs : ℝ) (J : Dyad T) :
    A2_so c obs J = (1 - mass (c.state.x J)) *
        (c.state.q c.arm * (obs / (c.p c.arm + c.state.rates J))) ^ 2 +
      c.state.x J c.arm * (obs / (c.p c.arm + c.state.rates J)) ^ 2 := by
  have hq : dot c.state.q (estimate c obs J) =
      c.state.q c.arm * (obs / (c.p c.arm + c.state.rates J)) := by
    unfold dot estimate
    simp [mul_ite]
  unfold A2_so
  simp only [Fintype.sum_option]
  rw [hq]
  simp only [complete]
  congr 1
  unfold estimate
  simp [ite_pow, mul_ite]

lemma A2_omdSecondOrder_eq [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (J : Dyad T) (n : ℕ) :
    omdSecondOrder ell j tau xi J n =
      ∑ t ∈ (rounds J).filter (fun t => t ≤ n ∧ (cont ell j tau xi t).main = false),
        A2_so (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J := rfl

lemma A2_omdRegret_eq [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T)
    (J : Dyad T) (n : ℕ) (u : Vec K) :
    omdRegret ell j tau xi J n u =
      ∑ t ∈ (rounds J).filter (fun t => t ≤ n ∧ (cont ell j tau xi t).main = false),
        dot (fun i => (cont ell j tau xi t).state.x J i - u i)
          (centered (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J) := rfl

lemma A2_round [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (hrate : ∀ J, rateSeed xi J ∈ Set.Ioo (0 : ℝ) 1)
    (t : ℕ) (ht : t ∈ Finset.Icc tau T) (hchal : (cont ell j tau xi t).main = false) :
    alpha T * ∑ J ∈ (cont ell j tau xi t).state.active,
        (-(dot ((cont ell j tau xi t).state.x J)
            (centered (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J)) +
          intervalRate K T j xi J / 2 *
            A2_so (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J)
      ≤ creditSample (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) +
        denominatorTerm (cont ell j tau xi t) := by
  obtain ⟨hep, hmain, hq, hqlow, hp, hqp, hact, hrates, hxpos, hmass, hcard, hmix, hcred, hZ⟩ :=
    cont_invariants hK hT ell hell j tau hj htau xi t ht
  set c := cont ell j tau xi t with hc
  set a := c.arm
  set obs := ell t a
  have hT1 : t ∈ Finset.Icc 1 T := by
    simp only [Finset.mem_Icc] at ht htau ⊢; omega
  have hobs := hell t hT1 a
  obtain ⟨hobs0, hobs1⟩ := hobs
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hqa0 : 0 < c.state.q a := lt_of_lt_of_le (by positivity) (hqlow a)
  have hqa1 : c.state.q a ≤ 1 := by
    have := Finset.single_le_sum (f := c.state.q) (fun i _ => hq.1 i) (Finset.mem_univ a)
    linarith [hq.2]
  have hpa : 0 < c.p a := by linarith [hqp a]
  have hαpos : 0 < alpha T := by
    unfold alpha
    have : 0 < L T := by
      unfold L; apply Nat.ceil_pos.mpr
      have : 1 < Real.log T := (constants_facts hK hT).1
      linarith
    positivity
  have hrpos : ∀ J ∈ c.state.active, 0 < c.state.rates J := by
    intro J hJ
    rw [hrates J hJ]
    unfold intervalRate
    have := (constants_facts hK hT).2.2.2.2.2.1 j
    have := (hrate J).1
    positivity
  have hcs : creditSample c obs = obs * (c.state.q a / c.p a - 1) := by
    unfold creditSample; rw [hchal]; rfl
  have hden : denominatorTerm c = alpha T * ∑ J ∈ c.state.active, c.state.rates J *
      (c.state.x J a / (c.p a * (c.p a + c.state.rates J)) +
        ((1 - mass (c.state.x J)) * c.state.q a + c.state.x J a) /
          (2 * (c.p a + c.state.rates J) ^ 2)) := by
    unfold denominatorTerm; rw [hchal]; rfl
  have hpeq : c.p a = (1 - alpha T * ∑ J ∈ c.state.active, mass (c.state.x J)) * c.state.q a +
      alpha T * ∑ J ∈ c.state.active, c.state.x J a := by
    have h := A2_choose_p (stateAfter ell (fun _ => xi) false tau j (t - 1)) t xi
    rw [← A2_cont_eq] at h
    rw [← hc] at h
    rw [h, hchal]
    simp only [Bool.false_eq_true, if_false]
  rw [hcs, hden]
  have hlhs : ∑ J ∈ c.state.active,
        (-(dot (c.state.x J) (centered c obs J)) + intervalRate K T j xi J / 2 * A2_so c obs J) =
      ∑ J ∈ c.state.active, (-((c.state.x J a - mass (c.state.x J) * c.state.q a) *
          (obs / (c.p a + c.state.rates J))) +
        c.state.rates J / 2 * ((1 - mass (c.state.x J)) *
          (c.state.q a * (obs / (c.p a + c.state.rates J))) ^ 2 +
          c.state.x J a * (obs / (c.p a + c.state.rates J)) ^ 2)) := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [A2_dot_centered, A2_so_eq, hrates J hJ]
  rw [hlhs]
  refine A2_round_sum c.state.active (fun J => mass (c.state.x J)) (fun J => c.state.x J a)
    (fun J => c.state.rates J) obs (c.state.q a) (c.p a) (alpha T) hobs0 hobs1 hqa0.le hqa1 hpa
    hrpos ?_ ?_ ?_ hαpos.le hpeq
  · intro J _
    unfold mass
    exact Finset.sum_nonneg fun i _ => (hxpos J i).le
  · intro J _; exact (hmass J).le
  · intro J _; exact (hxpos J a).le

lemma A2_regroup [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (n : ℕ) (hn : n ≤ T) (g : ℕ → Dyad T → ℝ) :
    ∑ t ∈ Finset.Icc tau n, (if (cont ell j tau xi t).main = false then
        ∑ J ∈ (cont ell j tau xi t).state.active, g t J else 0) =
      ∑ J ∈ future T tau, ∑ t ∈ (rounds J).filter
        (fun t => t ≤ n ∧ (cont ell j tau xi t).main = false), g t J := by
  have step1 : ∀ t ∈ Finset.Icc tau n, (if (cont ell j tau xi t).main = false then
        ∑ J ∈ (cont ell j tau xi t).state.active, g t J else 0) =
      ∑ J ∈ future T tau, (if ((cont ell j tau xi t).main = false ∧
        (first J ≤ t ∧ t ≤ last J)) then g t J else 0) := by
    intro t ht
    have ht' : t ∈ Finset.Icc tau T := by
      simp only [Finset.mem_Icc] at ht ⊢; omega
    have hact := (cont_invariants hK hT ell hell j tau hj htau xi t ht').2.2.2.2.2.2.1
    have hA : (cont ell j tau xi t).state.active =
        (future T tau).filter (fun J => first J ≤ t ∧ t ≤ last J) := by
      ext J; rw [hact J, Finset.mem_filter]
    rw [hA, Finset.sum_filter]
    split_ifs with hc
    · refine Finset.sum_congr rfl fun J _ => ?_
      simp [hc]
    · symm
      apply Finset.sum_eq_zero
      intro J _
      simp [hc]
  rw [Finset.sum_congr rfl step1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext t
  have hJf : tau ≤ first J := (Finset.mem_filter.mp hJ).2
  simp only [Finset.mem_filter, Finset.mem_Icc, rounds]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩; exact ⟨⟨h4, h5⟩, h2, h3⟩
  · rintro ⟨⟨h4, h5⟩, h2, h3⟩; exact ⟨⟨by omega, h2⟩, h3, h4, h5⟩

lemma A2_dot_sub (x u z : Vec K) : dot (fun i => x i - u i) z = dot x z - dot u z := by
  unfold dot; rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring

lemma A2_kl_single [NeZero K] (a : Fin K) :
    finiteKL (complete (fun i : Fin K => if i = a then (1 : ℝ) else 0)) (prior K T) =
      Real.log (1 / prior K T (some a)) := by
  unfold finiteKL
  rw [Fintype.sum_option]
  have hm : mass (fun i : Fin K => if i = a then (1 : ℝ) else 0) = 1 := by
    unfold mass; simp
  simp only [complete, hm, sub_self, if_true, zero_add]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma A2_kl_zero [NeZero K] :
    finiteKL (complete (fun _ : Fin K => (0 : ℝ))) (prior K T) =
      Real.log (1 / prior K T none) := by
  unfold finiteKL
  rw [Fintype.sum_option]
  have hm : mass (fun _ : Fin K => (0 : ℝ)) = 0 := by unfold mass; simp
  simp [complete, hm]

lemma A2_pathwise [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (u : ℕ → Fin K)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (hxi : ∀ a, xi a ∈ Set.Ioo (0 : ℝ) 1)
    (family : Finset (Dyad T)) (hfam : family ⊆ future T tau)
    (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    estimatedAdvantage ell u j tau xi family n -
      ∑ J ∈ family, alpha T / intervalRate K T j xi J *
        Real.log (1 / prior K T (some (u (first J)))) -
      2 / eta K T j - denominatorSum ell j tau xi n ≤ continuationCredit ell j tau xi n := by
  have hrate : ∀ J, rateSeed xi J ∈ Set.Ioo (0 : ℝ) 1 := fun J => hxi _
  have hnT : n ≤ T := (Finset.mem_Icc.mp hn).2
  have hn1 : n ∈ Finset.Icc 1 T := by
    simp only [Finset.mem_Icc] at hn htau ⊢; omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hαpos : 0 < alpha T := by
    unfold alpha
    have : 0 < L T := by
      unfold L; apply Nat.ceil_pos.mpr
      have : 1 < Real.log T := (constants_facts hK hT).1
      linarith
    positivity
  have hηpos : 0 < eta K T j := (constants_facts hK hT).2.2.2.2.2.1 j
  have hrpos : ∀ J, 0 < intervalRate K T j xi J := by
    intro J; unfold intervalRate; have := (hrate J).1; positivity
  have hαr : ∀ J, alpha T / intervalRate K T j xi J = rateSeed xi J / eta K T j := by
    intro J; unfold intervalRate; have := (hrate J).1; field_simp
  -- per-round g
  set g : ℕ → Dyad T → ℝ := fun t J =>
    -(dot ((cont ell j tau xi t).state.x J)
        (centered (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J)) +
      intervalRate K T j xi J / 2 *
        A2_so (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J with hg
  set F : Dyad T → Finset ℕ := fun J =>
    (rounds J).filter (fun t => t ≤ n ∧ (cont ell j tau xi t).main = false) with hF
  -- Step 1: credit + denominators ≥ α Σ_J Σ_t g
  have hsum : alpha T * ∑ J ∈ future T tau, ∑ t ∈ F J, g t J ≤
      continuationCredit ell j tau xi n + denominatorSum ell j tau xi n := by
    rw [← A2_regroup hK hT ell hell j tau hj htau xi n hnT g, Finset.mul_sum]
    unfold continuationCredit denominatorSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t ht
    have ht' : t ∈ Finset.Icc tau T := by
      simp only [Finset.mem_Icc] at ht ⊢; omega
    by_cases hc : (cont ell j tau xi t).main = false
    · rw [if_pos hc]
      exact A2_round hK hT ell hell j tau hj htau xi hrate t ht' hc
    · rw [if_neg hc, mul_zero]
      have hc' : (cont ell j tau xi t).main = true := by simpa using hc
      unfold creditSample denominatorTerm
      rw [hc']
      simp
  -- Step 2: identify Σ_t g with OMD quantities
  have hG : ∀ J, ∑ t ∈ F J, g t J = -(omdRegret ell j tau xi J n (fun _ => 0)) +
      intervalRate K T j xi J / 2 * omdSecondOrder ell j tau xi J n := by
    intro J
    rw [A2_omdRegret_eq, A2_omdSecondOrder_eq, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hg, sub_zero]
  -- Step 3: family part
  have hfamb : ∀ J ∈ family, alpha T * ∑ t ∈ F J,
        (dot (cont ell j tau xi t).state.q
            (estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J) -
          estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J (u (first J))) -
        alpha T / intervalRate K T j xi J * Real.log (1 / prior K T (some (u (first J))))
      ≤ alpha T * ∑ t ∈ F J, g t J := by
    intro J hJ
    set a := u (first J)
    set e : Vec K := fun i => if i = a then (1 : ℝ) else 0 with he
    have hsub : subSimplex e := by
      refine ⟨fun i => by simp only [he]; split_ifs <;> norm_num, ?_⟩
      simp [he]
    have hA1 := lemma_A_1 hK hT ell hell j tau hj htau xi hxi J (hfam hJ) n hn1 e hsub
    rw [A2_kl_single] at hA1
    have hsplit : omdRegret ell j tau xi J n e = omdRegret ell j tau xi J n (fun _ => 0) -
        ∑ t ∈ F J, (estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J a -
          dot (cont ell j tau xi t).state.q
            (estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J)) := by
      rw [A2_omdRegret_eq, A2_omdRegret_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [A2_dot_sub, A2_dot_sub]
      have : dot e (centered (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J) =
          centered (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J a := by
        unfold dot; simp [he]
      rw [this]
      have h0 : dot (fun _ : Fin K => (0 : ℝ))
          (centered (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J) = 0 := by
        unfold dot; simp
      rw [h0]; unfold centered; ring
    rw [hG J]
    have hr := hrpos J
    have hdiv : alpha T / intervalRate K T j xi J * Real.log (1 / prior K T (some a)) =
        alpha T * (Real.log (1 / prior K T (some a)) / intervalRate K T j xi J) := by ring
    rw [hdiv, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hαpos.le
    rw [hsplit] at hA1
    have : ∑ t ∈ F J, (dot (cont ell j tau xi t).state.q
            (estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J) -
          estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J a) =
        -∑ t ∈ F J, (estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J a -
          dot (cont ell j tau xi t).state.q
            (estimate (cont ell j tau xi t) (ell t (cont ell j tau xi t).arm) J)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [this]
    linarith
  -- Step 4: remaining intervals
  have hrestb : ∀ J ∈ future T tau, -(1 / (eta K T j * T)) ≤ alpha T * ∑ t ∈ F J, g t J := by
    intro J hJ
    have hsub : subSimplex (fun _ : Fin K => (0 : ℝ)) := ⟨fun _ => le_refl 0, by simp⟩
    have hA1 := lemma_A_1 hK hT ell hell j tau hj htau xi hxi J hJ n hn1 _ hsub
    rw [A2_kl_zero] at hA1
    rw [hG J]
    have hr := hrpos J
    have hpn : prior K T none = (T : ℝ) / (T + 1) := rfl
    have hkl0 : 0 ≤ Real.log (1 / prior K T none) := by
      rw [hpn]; apply Real.log_nonneg; rw [one_div_div, le_div_iff₀ hTpos]; linarith
    have hkl1 : Real.log (1 / prior K T none) ≤ 1 / T := by
      rw [hpn, one_div_div]
      have := Real.log_le_sub_one_of_pos (show 0 < ((T : ℝ) + 1) / T by positivity)
      have h2 : ((T : ℝ) + 1) / T - 1 = 1 / T := by field_simp; ring
      linarith
    have key : -(alpha T / intervalRate K T j xi J * Real.log (1 / prior K T none)) ≤
        alpha T * (-(omdRegret ell j tau xi J n (fun _ => 0)) +
          intervalRate K T j xi J / 2 * omdSecondOrder ell j tau xi J n) := by
      have h3 : alpha T / intervalRate K T j xi J * Real.log (1 / prior K T none) =
          alpha T * (Real.log (1 / prior K T none) / intervalRate K T j xi J) := by ring
      rw [h3, ← mul_neg]
      apply mul_le_mul_of_nonneg_left _ hαpos.le
      linarith
    have h4 : alpha T / intervalRate K T j xi J * Real.log (1 / prior K T none) ≤
        1 / (eta K T j * T) := by
      rw [hαr J]
      have hU := hrate J
      calc rateSeed xi J / eta K T j * Real.log (1 / prior K T none)
          ≤ 1 / eta K T j * (1 / T) := by
            apply mul_le_mul _ hkl1 hkl0 (by positivity)
            exact div_le_div_of_nonneg_right hU.2.le hηpos.le
        _ = 1 / (eta K T j * T) := by field_simp
    linarith
  -- Step 5: combine
  have hdy := dyadic_counts T (by omega)
  have hcardF : ((future T tau \ family).card : ℝ) ≤ 2 * T := by
    have h1 : (future T tau \ family).card ≤ (dyadics T).card :=
      (Finset.card_le_card Finset.sdiff_subset).trans
        (Finset.card_le_card (Finset.filter_subset _ _))
    have h2 := hdy.1
    exact_mod_cast h1.trans h2
  have hrest : -(2 / eta K T j) ≤
      ∑ J ∈ future T tau \ family, alpha T * ∑ t ∈ F J, g t J := by
    calc -(2 / eta K T j) ≤ ∑ J ∈ future T tau \ family, -(1 / (eta K T j * T)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : ((future T tau \ family).card : ℝ) * -(1 / (eta K T j * T)) =
              -(((future T tau \ family).card : ℝ) / T * (1 / eta K T j)) := by
            field_simp
          rw [this, neg_le_neg_iff]
          have h5 : ((future T tau \ family).card : ℝ) / T ≤ 2 := by
            rw [div_le_iff₀ hTpos]; linarith
          have h6 : (0 : ℝ) ≤ 1 / eta K T j := by positivity
          calc ((future T tau \ family).card : ℝ) / T * (1 / eta K T j) ≤ 2 * (1 / eta K T j) :=
                mul_le_mul_of_nonneg_right h5 h6
            _ = 2 / eta K T j := by ring
      _ ≤ _ := Finset.sum_le_sum fun J hJ => hrestb J (Finset.mem_sdiff.mp hJ).1
  have hfamsum : estimatedAdvantage ell u j tau xi family n -
        ∑ J ∈ family, alpha T / intervalRate K T j xi J *
          Real.log (1 / prior K T (some (u (first J)))) ≤
      ∑ J ∈ family, alpha T * ∑ t ∈ F J, g t J := by
    unfold estimatedAdvantage
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum hfamb
  have hsplitsum : ∑ J ∈ future T tau, ∑ t ∈ F J, g t J =
      ∑ J ∈ future T tau \ family, ∑ t ∈ F J, g t J + ∑ J ∈ family, ∑ t ∈ F J, g t J :=
    (Finset.sum_sdiff hfam).symm
  rw [hsplitsum, mul_add, Finset.mul_sum, Finset.mul_sum] at hsum
  linarith

end SwitchingRegret.Dyadic.A2

open SwitchingRegret.Dyadic SwitchingRegret.Dyadic.A2

theorem solution
    {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (S : ℕ) (hS : S < T) (u : ℕ → Fin K) (hu : switches T u ≤ S)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (f : FixedSeeds T) (hf : f.valid) (family : Finset (Dyad T))
    (hfamily : admissibleFamily tau u family) (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) :
    (challengeLaw T) {v | ∃ n ∈ Finset.Icc tau T,
      familyAdvantage ell u j tau (assemble f v) family n -
        armPenalty (K := K) j (assemble f v) family
          (fun J => 6 * (T : ℝ) * K / (δ * prior K T (some (u (first J))))) -
        2 / eta K T j - 4 * Gamma K T j tau (assemble f v) - 2 * Real.log (3 / δ) -
        2 * alpha T * Real.sqrt (T * Real.log (3 / δ)) > continuationCredit ell j tau (assemble f v) n}
      ≤ ENNReal.ofReal δ := by
  have hε0 : 0 < δ / 3 := by positivity
  have h3 := lemma_A_3 hK hT ell hell j tau hj htau f hf (δ / 3) hε0 (by linarith)
  have h4 := lemma_A_4 hK hT ell hell S hS u hu j tau hj htau f hf family hfamily (δ / 3) hε0
    (by linarith)
  have hinv : (1 : ℝ) / (δ / 3) = 3 / δ := one_div_div δ 3
  rw [hinv] at h3 h4
  set E3 := {v : ChallengeSeed T | ∃ n ∈ Finset.Icc tau T,
      3 * Gamma K T j tau (assemble f v) + (3 / 2 : ℝ) * Real.log (3 / δ) <
        denominatorSum ell j tau (assemble f v) n} with hE3
  set E4 := {v : ChallengeSeed T | ∃ n ∈ Finset.Icc tau T,
      familyAdvantage ell u j tau (assemble f v) family n -
        armPenalty (K := K) j (assemble f v) family (fun _ => 2 * (T : ℝ) * K / (δ / 3)) -
        Gamma K T j tau (assemble f v) - 2 * alpha T * Real.sqrt (T * Real.log (3 / δ)) -
        alpha T * Real.log (3 / δ) > estimatedAdvantage ell u j tau (assemble f v) family n}
    with hE4
  set N := {v : ChallengeSeed T | ∃ k, v k ∉ Set.Ioo (0 : ℝ) 1} with hN
  have hNnull : challengeLaw T N = 0 := by
    have : N = ⋃ k, (fun v : ChallengeSeed T => v k) ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ := by
      ext v; simp [hN]
    rw [this]
    apply measure_iUnion_null
    intro k
    unfold challengeLaw
    apply Measure.pi_eval_preimage_null
    unfold uniform01
    rw [Measure.restrict_apply' measurableSet_Ioo, Set.compl_inter_self, measure_empty]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hαhalf : alpha T ≤ 1 / 2 := by
    unfold alpha
    have h9 : (9 : ℝ) ≤ L T := by exact_mod_cast (constants_facts hK hT).2.2.2.1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hlog0 : 0 ≤ Real.log (3 / δ) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hd]; linarith
  have hsub : {v | ∃ n ∈ Finset.Icc tau T,
      familyAdvantage ell u j tau (assemble f v) family n -
        armPenalty (K := K) j (assemble f v) family
          (fun J => 6 * (T : ℝ) * K / (δ * prior K T (some (u (first J))))) -
        2 / eta K T j - 4 * Gamma K T j tau (assemble f v) - 2 * Real.log (3 / δ) -
        2 * alpha T * Real.sqrt (T * Real.log (3 / δ)) >
          continuationCredit ell j tau (assemble f v) n} ⊆ E3 ∪ E4 ∪ N := by
    intro v hv
    obtain ⟨n, hn, hgt⟩ := hv
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨hn3, hn4⟩, hnN⟩ := hcon
    have hvI : ∀ k, v k ∈ Set.Ioo (0 : ℝ) 1 := by
      intro k; by_contra hk; exact hnN ⟨k, hk⟩
    have hxi : ∀ a, assemble f v a ∈ Set.Ioo (0 : ℝ) 1 := by
      intro a
      rcases a with t | (t | (t | J))
      · simp only [assemble]; split_ifs <;> norm_num
      · exact hf.1 t
      · exact hvI t
      · exact hf.2 J
    have hD : denominatorSum ell j tau (assemble f v) n ≤
        3 * Gamma K T j tau (assemble f v) + (3 / 2 : ℝ) * Real.log (3 / δ) := by
      by_contra h; exact hn3 ⟨n, hn, lt_of_not_ge h⟩
    have hEA : familyAdvantage ell u j tau (assemble f v) family n -
        armPenalty (K := K) j (assemble f v) family (fun _ => 2 * (T : ℝ) * K / (δ / 3)) -
        Gamma K T j tau (assemble f v) - 2 * alpha T * Real.sqrt (T * Real.log (3 / δ)) -
        alpha T * Real.log (3 / δ) ≤ estimatedAdvantage ell u j tau (assemble f v) family n := by
      by_contra h; exact hn4 ⟨n, hn, lt_of_not_ge h⟩
    have hP := A2_pathwise hK hT ell hell u j tau hj htau (assemble f v) hxi family
      hfamily.1 n hn
    have hpen : armPenalty (K := K) j (assemble f v) family
          (fun J => 6 * (T : ℝ) * K / (δ * prior K T (some (u (first J))))) =
        armPenalty (K := K) j (assemble f v) family (fun _ => 2 * (T : ℝ) * K / (δ / 3)) +
          ∑ J ∈ family, alpha T / intervalRate K T j (assemble f v) J *
            Real.log (1 / prior K T (some (u (first J)))) := by
      unfold armPenalty
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← mul_add]
      congr 1
      have hπ : 0 < prior K T (some (u (first J))) := by
        show 0 < 1 / ((K : ℝ) * (T + 1)); positivity
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
      norm_num
    have hαl : alpha T * Real.log (3 / δ) ≤ 1 / 2 * Real.log (3 / δ) :=
      mul_le_mul_of_nonneg_right hαhalf hlog0
    rw [hpen] at hgt
    linarith
  calc challengeLaw T _ ≤ challengeLaw T (E3 ∪ E4 ∪ N) := measure_mono hsub
    _ ≤ challengeLaw T E3 + challengeLaw T E4 + challengeLaw T N := by
        refine (measure_union_le _ _).trans ?_
        gcongr
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (2 * (δ / 3)) + 0 := by
        rw [hNnull]; gcongr
    _ = ENNReal.ofReal δ := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
