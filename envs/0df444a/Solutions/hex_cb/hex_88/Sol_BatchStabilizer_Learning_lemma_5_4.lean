-- Prove2me | solution 1 for BatchStabilizer.Learning.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T09:12:40.006346+00:00
-- url     : https://prove2.me/submissions/6f470c5c-5fc4-454d-b4f6-bb9de3afb80f

import Mathlib
import Definitions.hex_9e.hex_4b.Def_BatchStabilizer_Learning_Target

open scoped BigOperators Matrix
open Finset

namespace ChangK
open BatchStabilizer.Learning

abbrev V (n : ℕ) := Fin n → ZMod 2

theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem univ_zmod2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

/-- law of the bit `x ⬝ᵥ u` under `ν` -/
def q {n : ℕ} (ν : V n → ℝ) (x : V n) (b : ZMod 2) : ℝ :=
  ∑ u, if x ⬝ᵥ u = b then ν u else 0

theorem q_nonneg {n : ℕ} {ν : V n → ℝ} (hν0 : ∀ u, 0 ≤ ν u) (x : V n) (b : ZMod 2) :
    0 ≤ q ν x b :=
  Finset.sum_nonneg (fun u _ => by split_ifs <;> simp [hν0 u])

theorem q_sum {n : ℕ} (ν : V n → ℝ) (x : V n) : ∑ b, q ν x b = ∑ u, ν u := by
  unfold q; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_ite_eq]; simp

theorem q_ge {n : ℕ} {ν : V n → ℝ} (hν0 : ∀ u, 0 ≤ ν u) (x u : V n) :
    ν u ≤ q ν x (x ⬝ᵥ u) := by
  unfold q
  have := Finset.single_le_sum (f := fun v => if x ⬝ᵥ v = x ⬝ᵥ u then ν v else 0)
    (fun v _ => by split_ifs <;> simp [hν0 v]) (Finset.mem_univ u)
  simpa using this

theorem fourier_eq {n : ℕ} (ν : V n → ℝ) (x : V n) :
    binFourier ν x = q ν x 0 - q ν x 1 := by
  unfold binFourier q signZ
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases zmod2_cases (x ⬝ᵥ u) with h | h <;> simp [h]

theorem binEntropy_eq (p : ℝ) :
    Real.binEntropy p = -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
  rw [Real.binEntropy]; simp only [Real.log_inv]; ring

/-- `Σ_b q_b log q_b = -binEntropy (q 1)` -/
theorem sum_q_log {n : ℕ} {ν : V n → ℝ} (h1 : ∑ u, ν u = 1) (x : V n) :
    ∑ b, q ν x b * Real.log (q ν x b) = -Real.binEntropy (q ν x 1) := by
  have hs := q_sum ν x
  rw [h1, univ_zmod2, Finset.sum_pair (by decide)] at hs
  have h0 : q ν x 0 = 1 - q ν x 1 := by linarith
  rw [univ_zmod2, Finset.sum_pair (by decide), binEntropy_eq, h0]; ring

/-- binary entropy is below its value at `(1-ε)/2` when the bias exceeds `ε` -/
theorem binEntropy_le_of_bias {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) (hε1 : ε < 1)
    (hb : ε < |1 - 2 * p|) : Real.binEntropy p ≤ Real.binEntropy ((1 - ε) / 2) := by
  have hmono := Real.binEntropy_strictMonoOn
  rcases le_or_gt p (1 / 2) with hp | hp
  · have hlt : p < (1 - ε) / 2 := by
      rw [abs_of_nonneg (by linarith)] at hb; linarith
    exact (hmono ⟨hp0, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hlt).le
  · have hlt : 1 - p < (1 - ε) / 2 := by
      rw [abs_of_neg (by linarith)] at hb; linarith
    rw [← Real.binEntropy_one_sub p]
    exact (hmono ⟨by linarith, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hlt).le

/-- fibres of `u ↦ (x_i ⬝ u)_i` for a linearly independent family -/
theorem fiber_card {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → V n)
    (hx : LinearIndependent (ZMod 2) x) (β : ι → ZMod 2) :
    2 ^ Fintype.card ι * (Finset.univ.filter (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).card ≤ 2 ^ n := by
  classical
  set M : Matrix ι (Fin n) (ZMod 2) := Matrix.of x with hM
  set L := M.mulVecLin with hL
  have hLu : ∀ u, L u = fun i => x i ⬝ᵥ u := by
    intro u; funext i; rfl
  have hrank : Module.finrank (ZMod 2) (LinearMap.range L) = Fintype.card ι := by
    have h1 : M.rank = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range M.row)) :=
      Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank] at h1
    rw [h1]
    have : M.row = x := rfl
    rw [this, finrank_span_eq_card hx]
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [hrank, Module.finrank_fin_fun] at hsum
  have hker : Fintype.card (LinearMap.ker L) = 2 ^ (n - Fintype.card ι) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]; congr 1; omega
  have hkerF : (Finset.univ.filter (fun v : V n => v ∈ LinearMap.ker L)).card
      = 2 ^ (n - Fintype.card ι) := by
    rw [← Fintype.card_subtype, ← hker]
  have hfib : (Finset.univ.filter (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).card ≤
      2 ^ (n - Fintype.card ι) := by
    by_cases hne : (Finset.univ.filter (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).Nonempty
    · obtain ⟨u0, hu0⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0
      rw [← hkerF]
      refine Finset.card_le_card_of_injOn (fun u => u - u0) ?_ ?_
      · intro u hu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          LinearMap.mem_ker, map_sub, hLu]
        funext i; simp [hu i, hu0 i]
      · intro u _ v _ h; simpa using h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hle : Fintype.card ι ≤ n := by omega
  calc 2 ^ Fintype.card ι * _ ≤ 2 ^ Fintype.card ι * 2 ^ (n - Fintype.card ι) :=
        Nat.mul_le_mul_left _ hfib
    _ = 2 ^ n := by rw [← pow_add]; congr 1; omega


theorem sum_nu_log_q {n : ℕ} (ν : V n → ℝ) (x : V n) :
    ∑ u, ν u * Real.log (q ν x (x ⬝ᵥ u)) = ∑ b, q ν x b * Real.log (q ν x b) := by
  unfold q
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_ite_eq]; simp

/-- the product distribution has total mass at most `2^{n-D}` -/
theorem sum_Q_le {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ν : V n → ℝ}
    (hν0 : ∀ u, 0 ≤ ν u) (hν1 : ∑ u, ν u = 1) (x : ι → V n)
    (hx : LinearIndependent (ZMod 2) x) :
    (∑ u, ∏ i, q ν (x i) (x i ⬝ᵥ u)) * 2 ^ Fintype.card ι ≤ 2 ^ n := by
  classical
  have e1 : ∀ u : V n, ∏ i, q ν (x i) (x i ⬝ᵥ u)
      = ∑ β : ι → ZMod 2, if (∀ i, x i ⬝ᵥ u = β i) then ∏ i, q ν (x i) (β i) else 0 := by
    intro u
    have : ∀ β : ι → ZMod 2, (∀ i, x i ⬝ᵥ u = β i) ↔ (fun i => x i ⬝ᵥ u) = β := by
      intro β; rw [funext_iff]
    simp_rw [this]
    rw [Finset.sum_ite_eq]; simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ β : ι → ZMod 2, (∑ u : V n, if (∀ i, x i ⬝ᵥ u = β i) then ∏ i, q ν (x i) (β i) else 0)
      = (∏ i, q ν (x i) (β i)) *
        ((Finset.univ.filter (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).card : ℝ) := by
    intro β
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [e2]
  have hP : ∀ β : ι → ZMod 2, 0 ≤ ∏ i, q ν (x i) (β i) :=
    fun β => Finset.prod_nonneg (fun i _ => q_nonneg hν0 _ _)
  have hF : ∀ β : ι → ZMod 2, ((Finset.univ.filter (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).card : ℝ)
      * 2 ^ Fintype.card ι ≤ 2 ^ n := by
    intro β
    have := fiber_card x hx β
    have h' : ((2 ^ Fintype.card ι * (Finset.univ.filter
        (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).card : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'; linarith
  have htot : ∑ β : ι → ZMod 2, ∏ i, q ν (x i) (β i) = 1 := by
    rw [← Fintype.prod_sum (fun i b => q ν (x i) b)]
    exact Finset.prod_eq_one (fun i _ => by rw [q_sum, hν1])
  calc (∑ β : ι → ZMod 2, (∏ i, q ν (x i) (β i)) *
        ((Finset.univ.filter (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).card : ℝ)) * 2 ^ Fintype.card ι
      = ∑ β : ι → ZMod 2, (∏ i, q ν (x i) (β i)) *
        (((Finset.univ.filter (fun u : V n => ∀ i, x i ⬝ᵥ u = β i)).card : ℝ) * 2 ^ Fintype.card ι) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun β _ => by ring)
    _ ≤ ∑ β : ι → ZMod 2, (∏ i, q ν (x i) (β i)) * 2 ^ n :=
        Finset.sum_le_sum (fun β _ => mul_le_mul_of_nonneg_left (hF β) (hP β))
    _ = 2 ^ n := by rw [← Finset.sum_mul, htot, one_mul]

/-- Chang-type bound, in nats. -/
theorem chang_nats {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (ν : V n → ℝ)
    (hν0 : ∀ u, 0 ≤ ν u) (hν1 : ∑ u, ν u = 1) (c : ℝ) (hc : 1 ≤ c) (hνc : ∀ u, ν u ≤ c / 2 ^ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (x : ι → V n) (hx : LinearIndependent (ZMod 2) x)
    (hbig : ∀ i, ε < |binFourier ν (x i)|) :
    (Fintype.card ι : ℝ) * (Real.log 2 - Real.binEntropy ((1 - ε) / 2)) ≤ Real.log c := by
  set D := Fintype.card ι
  set K : ℝ := 2 ^ D / 2 ^ n with hK
  have hKpos : 0 < K := by positivity
  set Q : V n → ℝ := fun u => ∏ i, q ν (x i) (x i ⬝ᵥ u) with hQ
  have hQnn : ∀ u, 0 ≤ Q u := fun u => Finset.prod_nonneg (fun i _ => q_nonneg hν0 _ _)
  -- per-point Gibbs
  have hpt : ∀ u, ν u * (∑ i, Real.log (q ν (x i) (x i ⬝ᵥ u))) + ν u * Real.log K
      - ν u * Real.log (ν u) ≤ Q u * K - ν u := by
    intro u
    rcases (hν0 u).lt_or_eq with hpos | hzero
    · have hqpos : ∀ i, 0 < q ν (x i) (x i ⬝ᵥ u) := fun i => lt_of_lt_of_le hpos (q_ge hν0 _ _)
      have hQpos : 0 < Q u := Finset.prod_pos (fun i _ => hqpos i)
      have hlogQ : Real.log (Q u) = ∑ i, Real.log (q ν (x i) (x i ⬝ᵥ u)) :=
        Real.log_prod (fun i _ => (hqpos i).ne')
      rw [← hlogQ]
      have hl := Real.log_le_sub_one_of_pos (show 0 < Q u * K / ν u by positivity)
      rw [Real.log_div (by positivity) hpos.ne', Real.log_mul hQpos.ne' hKpos.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl hpos.le
      have e : ν u * (Q u * K / ν u - 1) = Q u * K - ν u := by field_simp
      rw [e] at this
      linarith
    · rw [← hzero]; simp only [zero_mul, sub_zero, add_zero, zero_sub]
      have := mul_nonneg (hQnn u) hKpos.le
      simp; linarith
  have hsumQ : (∑ u, Q u) * K ≤ 1 := by
    have h := sum_Q_le hν0 hν1 x hx
    rw [hK, ← mul_div_assoc, div_le_one (by positivity)]
    exact h
  have hgibbs := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hpt u)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hν1, one_mul, ← Finset.sum_mul] at hgibbs
  -- the cross-entropy term
  have hcross : ∑ u, ν u * ∑ i, Real.log (q ν (x i) (x i ⬝ᵥ u))
      = -∑ i, Real.binEntropy (q ν (x i) 1) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sum_nu_log_q, sum_q_log hν1]
  -- the flatness term
  have hflat : ∑ u, ν u * Real.log (ν u) ≤ Real.log c - n * Real.log 2 := by
    have : ∀ u, ν u * Real.log (ν u) ≤ ν u * Real.log (c / 2 ^ n) := by
      intro u
      rcases (hν0 u).lt_or_eq with hpos | hzero
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (hνc u)) hpos.le
      · rw [← hzero]; simp
    calc ∑ u, ν u * Real.log (ν u) ≤ ∑ u, ν u * Real.log (c / 2 ^ n) := Finset.sum_le_sum (fun u _ => this u)
      _ = Real.log c - n * Real.log 2 := by
        rw [← Finset.sum_mul, hν1, one_mul, Real.log_div (by linarith) (by positivity),
          Real.log_pow]
  have hlogK : Real.log K = D * Real.log 2 - n * Real.log 2 := by
    rw [hK, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  -- entropy bounds
  have hent : ∀ i, Real.binEntropy (q ν (x i) 1) ≤ Real.binEntropy ((1 - ε) / 2) := by
    intro i
    have hs := q_sum ν (x i)
    rw [hν1, univ_zmod2, Finset.sum_pair (by decide)] at hs
    have h0 := q_nonneg hν0 (x i) 0
    have h1 := q_nonneg hν0 (x i) 1
    apply binEntropy_le_of_bias h1 (by linarith) hε0 hε1
    have := hbig i
    rw [fourier_eq] at this
    have e : q ν (x i) 0 - q ν (x i) 1 = 1 - 2 * q ν (x i) 1 := by linarith
    rwa [e] at this
  have hsument : ∑ i, Real.binEntropy (q ν (x i) 1) ≤ D * Real.binEntropy ((1 - ε) / 2) := by
    calc ∑ i, Real.binEntropy (q ν (x i) 1) ≤ ∑ _i : ι, Real.binEntropy ((1 - ε) / 2) :=
          Finset.sum_le_sum (fun i _ => hent i)
      _ = D * Real.binEntropy ((1 - ε) / 2) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [hcross, hlogK] at hgibbs
  nlinarith


end ChangK

open BatchStabilizer.Learning in
theorem solution {n : ℕ} (ν : (Fin n → ZMod 2) → ℝ) (hν0 : ∀ u, 0 ≤ ν u)
    (hν1 : ∑ u, ν u = 1) (c : ℝ) (hc : 1 ≤ c) (hνc : ∀ u, ν u ≤ c / 2 ^ n)
    (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) :
    (Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) {x : Fin n → ZMod 2 | x ≠ 0 ∧ ϵ < |binFourier ν x|}) : ℝ) ≤
      Real.logb 2 c / (1 - H2 ((1 - ϵ) / 2)) := by
  classical
  set S : Set (Fin n → ZMod 2) := {x | x ≠ 0 ∧ ϵ < |binFourier ν x|} with hS
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent (ZMod 2) S
  letI : Fintype b := Fintype.ofFinite b
  have hfr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) = Fintype.card b := by
    rw [← hspan]
    have := finrank_span_eq_card hli
    rwa [Subtype.range_coe] at this
  rw [hfr]
  have hmain := ChangK.chang_nats ν hν0 hν1 c hc hνc ϵ hϵ0 hϵ1 (fun i : b => (i : Fin n → ZMod 2))
    hli (fun i => (hbS i.2).2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : Real.binEntropy ((1 - ϵ) / 2) < Real.log 2 := by
    rw [Real.binEntropy_lt_log_two]; intro h; linarith
  have e : Real.logb 2 c / (1 - H2 ((1 - ϵ) / 2))
      = Real.log c / (Real.log 2 - Real.binEntropy ((1 - ϵ) / 2)) := by
    unfold H2 Real.logb
    field_simp
  rw [e, le_div_iff₀ (by linarith)]
  exact hmain
