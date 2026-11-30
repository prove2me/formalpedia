-- Prove2me | solution 1 for FuchsThesis.HonestExpert.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:28:23.91521+00:00
-- url     : https://prove2.me/submissions/ed4da7fe-1612-4270-a509-c181ca910a1d

import Definitions.hex_78.hex_dd.Def_FuchsThesis_HonestExpert_KeepsHonest
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCH
open FuchsThesis.HonestExpert Filter Topology
variable {n : ℕ} {F : Fin n → ℝ → ℝ}

/-- Honesty restricted to two coordinates, the rest of the mass on the others. -/
theorem pair (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpr : p < r) (hqr : q < r) (hr : r < 1) :
    p * F i q + (r - p) * F j (r - q) ≤ p * F i p + (r - p) * F j (r - p) := by
  classical
  set R : Finset (Fin n) := (Finset.univ.erase i).erase j with hR
  have jm : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ _⟩
  have card : R.card = n - 2 := by
    rw [hR, Finset.card_erase_of_mem jm, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have cpos : 0 < R.card := by omega
  have cR : (0:ℝ) < R.card := by exact_mod_cast cpos
  set e : ℝ := (1 - r) / R.card with he
  have e0 : 0 < e := div_pos (by linarith) cR
  set D : ℝ → Fin n → ℝ := fun x k => if k = i then x else if k = j then r - x else e with hD
  have split : ∀ f : Fin n → ℝ, ∑ k, f k = f i + f j + ∑ k ∈ R, f k := by
    intro f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f jm, add_assoc]
  have Ri : ∀ x, ∀ k ∈ R, D x k = e := by
    intro x k hk
    have a := Finset.mem_erase.1 hk
    have b := Finset.mem_erase.1 a.2
    simp only [hD, if_neg b.1, if_neg a.1]
  have Di : ∀ x, D x i = x := fun x => by simp only [hD, if_true]
  have Dj : ∀ x, D x j = r - x := fun x => by simp only [hD, if_neg (Ne.symm hij), if_true]
  have dist : ∀ x, 0 < x → x < r → IsPosDist (D x) := by
    intro x x0 xr
    refine ⟨fun k => ?_, ?_⟩
    · simp only [hD]
      split_ifs
      · exact x0
      · linarith
      · exact e0
    · rw [split, Di, Dj, Finset.sum_congr rfl (Ri x), Finset.sum_const, nsmul_eq_mul, he, mul_div_cancel₀ _ cR.ne']
      ring
  have h := hF (D p) (D q) (dist p hp hpr) (dist q hq hqr)
  rw [split (fun k => D p k * F k (D q k)), split (fun k => D p k * F k (D p k))] at h
  simp only [Di, Dj] at h
  have rest : ∑ k ∈ R, D p k * F k (D q k) = ∑ k ∈ R, D p k * F k (D p k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Ri q k hk, Ri p k hk]
  rw [rest] at h
  linarith

theorem deriv_rel (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) {p r : ℝ} (hp : 0 < p) (hpr : p < r) (hr : r < 1)
    (hd : DifferentiableAt ℝ (F j) (r - p)) :
    HasDerivAt (F i) ((r - p) / p * deriv (F j) (r - p)) p := by
  set d := deriv (F j) (r - p) with hdd
  rw [hasDerivAt_iff_tendsto_slope]
  -- difference quotient of F j along the reflected argument
  set sj : ℝ → ℝ := fun q => (F j (r - q) - F j (r - p)) / (p - q) with hsj
  have tj : Tendsto sj (𝓝[≠] p) (𝓝 d) := by
    have h := hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
    have m : Tendsto (fun q => r - q) (𝓝[≠] p) (𝓝[≠] (r - p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        intro c
        have : r - q = r - p := c
        exact hq (by simp only [Set.mem_singleton_iff]; linarith)
    refine (h.comp m).congr' ?_
    filter_upwards with q
    simp only [Function.comp, slope_def_field, hsj]
    congr 1
    ring
  have t1 : Tendsto (fun q => (r - p) / p * sj q) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := tj.const_mul _
  have t2 : Tendsto (fun q => (r - q) / q * sj q) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := by
    have c : Tendsto (fun q : ℝ => (r - q) / q) (𝓝 p) (𝓝 ((r - p) / p)) :=
      (tendsto_const_nhds.sub tendsto_id).div tendsto_id hp.ne'
    exact (c.mono_left nhdsWithin_le_nhds).mul tj
  have lo : Tendsto (fun q => min ((r - p) / p * sj q) ((r - q) / q * sj q)) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := by
    have := t1.min t2; rwa [min_self] at this
  have hi : Tendsto (fun q => max ((r - p) / p * sj q) ((r - q) / q * sj q)) (𝓝[≠] p) (𝓝 ((r - p) / p * d)) := by
    have := t1.max t2; rwa [max_self] at this
  have near : ∀ᶠ q in 𝓝[≠] p, q ∈ Set.Ioo 0 r ∧ q ≠ p := by
    have a : ∀ᶠ q in 𝓝[≠] p, q ∈ Set.Ioo 0 r := nhdsWithin_le_nhds (Ioo_mem_nhds hp hpr)
    exact a.and self_mem_nhdsWithin
  have between : ∀ᶠ q in 𝓝[≠] p, min ((r - p) / p * sj q) ((r - q) / q * sj q) ≤ slope (F i) p q
      ∧ slope (F i) p q ≤ max ((r - p) / p * sj q) ((r - q) / q * sj q) := by
    filter_upwards [near] with q hq
    obtain ⟨⟨q0, qr⟩, qp⟩ := hq
    have a := pair hn hF hij hp q0 hpr qr hr
    have b := pair hn hF hij q0 hp qr hpr hr
    set dj := F j (r - q) - F j (r - p) with hdj
    set di := F i p - F i q with hdi
    have A : (r - p) / p * dj ≤ di := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      have e : (r - p) * dj = (r - p) * F j (r - q) - (r - p) * F j (r - p) := by rw [hdj]; ring
      have f : di * p = p * F i p - p * F i q := by rw [hdi]; ring
      linarith
    have B : di ≤ (r - q) / q * dj := by
      rw [div_mul_eq_mul_div, le_div_iff₀ q0]
      have e : (r - q) * dj = (r - q) * F j (r - q) - (r - q) * F j (r - p) := by rw [hdj]; ring
      have f : di * q = q * F i p - q * F i q := by rw [hdi]; ring
      linarith
    have sl : slope (F i) p q = di / (p - q) := by
      rw [slope_def_field, hdi]
      rw [← neg_sub (F i p), ← neg_sub p q, neg_div_neg_eq]
    have s1 : (r - p) / p * sj q = ((r - p) / p * dj) / (p - q) := by simp only [hsj, ← hdj]; ring
    have s2 : (r - q) / q * sj q = ((r - q) / q * dj) / (p - q) := by simp only [hsj, ← hdj]; ring
    rw [sl, s1, s2]
    rcases lt_or_gt_of_ne qp with c | c
    · have pos : 0 < p - q := by linarith
      exact ⟨(min_le_left _ _).trans (div_le_div_of_nonneg_right A pos.le),
        (div_le_div_of_nonneg_right B pos.le).trans (le_max_right _ _)⟩
    · have neg : p - q < 0 := by linarith
      exact ⟨(min_le_right _ _).trans (div_le_div_of_nonpos_of_le neg.le B),
        (div_le_div_of_nonpos_of_le neg.le A).trans (le_max_left _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (between.mono (fun _ h => h.1)) (between.mono (fun _ h => h.2))

theorem mono (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) : MonotoneOn (F i) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with c | c
  · rw [c]
  set r : ℝ := (1 + b)/2 with hr
  have br : b < r := by rw [hr]; linarith [hb.2]
  have r1 : r < 1 := by rw [hr]; linarith [hb.2]
  have ar : a < r := c.trans br
  have x := pair hn hF hij ha.1 hb.1 ar br r1
  have y := pair hn hF hij hb.1 ha.1 br ar r1
  -- eliminate the second coordinate
  have u : 0 < r - a := by linarith
  have v : 0 < r - b := by linarith
  have X := mul_le_mul_of_nonneg_left x v.le
  have Y := mul_le_mul_of_nonneg_left y u.le
  have key : 0 ≤ (b * (r - a) - a * (r - b)) * (F i b - F i a) := by nlinarith [X, Y]
  have coef : 0 < b * (r - a) - a * (r - b) := by
    have : b * (r - a) - a * (r - b) = r * (b - a) := by ring
    rw [this]; exact mul_pos (by linarith [ha.1]) (by linarith)
  have := nonneg_of_mul_nonneg_right key coef
  linarith

theorem diff_all (hn : 3 ≤ n) (hF : KeepsHonest F) {i j : Fin n} (hij : i ≠ j) :
    ∀ p ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (F i) p := by
  intro p hp
  have ae := (mono hn hF (Ne.symm hij)).ae_differentiableWithinAt_of_mem
  have ex : ∃ x ∈ Set.Ioo (0:ℝ) (1 - p), DifferentiableAt ℝ (F j) x := by
    by_contra c
    push Not at c
    have sub : Set.Ioo (0:ℝ) (1 - p) ⊆ {x | ¬ (x ∈ Set.Ioo (0:ℝ) 1 → DifferentiableWithinAt ℝ (F j) (Set.Ioo 0 1) x)} := by
      intro x hx h
      have m : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx.1, by linarith [hx.2, hp.1]⟩
      exact c x hx ((h m).differentiableAt (isOpen_Ioo.mem_nhds m))
    have z := MeasureTheory.measure_mono_null sub (MeasureTheory.ae_iff.1 ae)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at z
    linarith [hp.2]
  obtain ⟨x, hx, dx⟩ := ex
  have e : p + x - p = x := by ring
  exact (deriv_rel hn hF hij (r := p + x) hp.1 (by linarith [hx.1]) (by linarith [hx.2]) (by rw [e]; exact dx)).differentiableAt

end WCH
end

namespace FuchsThesis.HonestExpert

/-- **Theorem 2.3 (Aczél): only the logarithmic payoff keeps the expert honest
(corrected: `α ≥ 0`).**
Fuchs, *Distinguishability and Accessible Information in Quantum Theory*, arXiv:quant-ph/9601020v1,
§2.3.1, Theorem 2.3, eqs. (2.47)–(2.48), p.21 (PDF p.30): "Let n ≥ 3. Then the inequality
∑_{k=1}^n p_k F_k(q_k) ≤ ∑_{k=1}^n p_k F_k(p_k) (2.47) is satisfied for all n-point probability
distributions (p₁, …, pₙ) and (q₁, …, qₙ) if and only if there exist constants α and γ₁, …, γₙ such
that F_k(p) = α ln p + γ_k (2.48), for all k = 1, 2, …, n."

For `n ≥ 3` and payoff functions `F_k`, the inequality (2.47) holds for every pair of strictly
positive `n`-point distributions if and only if there are `α ≥ 0` and `γ₁, …, γₙ` with
`F_k(p) = α ln p + γ_k` for every `k` and every `p ∈ (0, 1)`.

**Correction.** The printed theorem lets `α` be any constant; the "if" direction fails for `α < 0`:
`n = 3`, `α = −1`, `γ_k = 0`, `p = (½, ¼, ¼)`, `q = (⅓, ⅓, ⅓)` give `∑ p_k F_k(q_k) = ln 3 ≈ 1.0986 >
∑ p_k F_k(p_k) = (3/2) ln 2 ≈ 1.0397`. The proof derives `α ≥ 0` ((2.67)–(2.68), p.23).

**Formalization Note.** Distributions are strictly positive (`KeepsHonest`, `IsPosDist`) and (2.48)
is asserted on `(0, 1)`, the set of values their coordinates take for `n ≥ 3`: the logarithm in
(2.48) is undefined at `0`. `ln` is `Real.log`. Outcomes are indexed by `Fin n`. -/
theorem _root_.solution {n : ℕ} (hn : 3 ≤ n) (F : Fin n → ℝ → ℝ) :
    KeepsHonest F ↔
      ∃ α : ℝ, 0 ≤ α ∧ ∃ γ : Fin n → ℝ, ∀ k, ∀ p ∈ Set.Ioo (0 : ℝ) 1,
        F k p = α * Real.log p + γ k  := by
  classical
  constructor
  · intro hF
    have n0 : 0 < n := by omega
    set i0 : Fin n := ⟨0, n0⟩ with hi0
    set i1 : Fin n := ⟨1, by omega⟩ with hi1
    have ne01 : i0 ≠ i1 := by rw [hi0, hi1]; simp [Fin.ext_iff]
    have all : ∀ i j : Fin n, i ≠ j → ∀ p x : ℝ, 0 < p → 0 < x → p + x < 1 → p * deriv (F i) p = x * deriv (F j) x := by
      intro i j hij p x hp hx h1
      have m : x ∈ Set.Ioo (0:ℝ) 1 := ⟨hx, by linarith⟩
      have e : p + x - p = x := by ring
      have h := WCH.deriv_rel hn hF hij (r := p + x) hp (by linarith) h1 (by rw [e]; exact WCH.diff_all hn hF (Ne.symm hij) x m)
      rw [e] at h
      rw [h.deriv, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
    have other : ∀ k : Fin n, ∃ j, k ≠ j := by
      intro k
      by_cases c : k = i0
      · exact ⟨i1, by rw [c]; exact ne01⟩
      · exact ⟨i0, c⟩
    have diffk : ∀ k, ∀ p ∈ Set.Ioo (0:ℝ) 1, DifferentiableAt ℝ (F k) p := by
      intro k
      obtain ⟨j, hj⟩ := other k
      exact WCH.diff_all hn hF hj
    set α : ℝ := (1/4) * deriv (F i0) (1/4) with hα
    have base : ∀ k : Fin n, k ≠ i0 → ∀ p ∈ Set.Ioo (0:ℝ) 1, p * deriv (F k) p = α := by
      intro k hk p hp
      set x := min (1/4) ((1 - p)/2) with hx
      have x0 : 0 < x := lt_min (by norm_num) (by linarith [hp.2])
      have a : p + x < 1 := by
        have : x ≤ (1-p)/2 := min_le_right _ _
        linarith [hp.2]
      have b : (1/4:ℝ) + x < 1 := by
        have : x ≤ 1/4 := min_le_left _ _
        linarith
      rw [all k i0 hk p x hp.1 x0 a, ← all k i0 hk (1/4) x (by norm_num) x0 b,
        all k i0 hk (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)]
    have every : ∀ k : Fin n, ∀ p ∈ Set.Ioo (0:ℝ) 1, p * deriv (F k) p = α := by
      intro k p hp
      by_cases c : k = i0
      · rw [c]
        set x := min (1/4) ((1 - p)/2) with hx
        have x0 : 0 < x := lt_min (by norm_num) (by linarith [hp.2])
        have a : p + x < 1 := by
          have : x ≤ (1-p)/2 := min_le_right _ _
          linarith [hp.2]
        rw [all i0 i1 ne01 p x hp.1 x0 a]
        exact base i1 (Ne.symm ne01) x ⟨x0, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
      · exact base k c p hp
    have α0 : 0 ≤ α := by
      have m : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
      refine mul_nonneg (by norm_num) ?_
      have h := (WCH.mono hn hF ne01).derivWithin_nonneg (x := (1/4:ℝ))
      rwa [derivWithin_of_isOpen isOpen_Ioo m] at h
    have integ : ∀ k : Fin n, ∃ γ : ℝ, ∀ p ∈ Set.Ioo (0:ℝ) 1, F k p = α * Real.log p + γ := by
      intro k
      set D : ℝ → ℝ := fun p => F k p - α * Real.log p with hD
      have dD : ∀ p ∈ Set.Ioo (0:ℝ) 1, HasDerivAt D 0 p := by
        intro p hp
        have a := (diffk k p hp).hasDerivAt.sub ((Real.hasDerivAt_log hp.1.ne').const_mul α)
        have e : deriv (F k) p - α * p⁻¹ = 0 := by
          rw [← every k p hp]
          have := hp.1.ne'
          field_simp
          ring
        rwa [e] at a
      refine ⟨D (1/4), fun p hp => ?_⟩
      have m : (1/4:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num
      have c := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun x hx => (dD x hx).differentiableAt.differentiableWithinAt) (fun x hx => (dD x hx).deriv) hp m
      rw [← c]
      simp only [hD]
      ring
    choose γ hγ using integ
    exact ⟨α, α0, γ, hγ⟩
  · rintro ⟨α, α0, γ, h⟩ p q hp hq
    have lt1 : ∀ (r : Fin n → ℝ), FuchsThesis.HonestExpert.IsPosDist r → ∀ k, r k ∈ Set.Ioo (0:ℝ) 1 := by
      intro r hr k
      refine ⟨hr.1 k, ?_⟩
      have : ∃ j, j ≠ k := by
        haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
        exact exists_ne k
      obtain ⟨j, hj⟩ := this
      have two : r k + r j ≤ ∑ i, r i := by
        rw [← Finset.sum_pair (Ne.symm hj)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hr.1 i).le)
      rw [hr.2] at two
      linarith [hr.1 j]
    have e : ∀ r : Fin n → ℝ, FuchsThesis.HonestExpert.IsPosDist r → ∑ k, p k * F k (r k) = α * ∑ k, p k * Real.log (r k) + ∑ k, p k * γ k := by
      intro r hr
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [h k (r k) (lt1 r hr k)]; ring
    rw [e q hq, e p hp]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ α0) le_rfl
    have : ∀ k, p k * Real.log (q k) - p k * Real.log (p k) ≤ q k - p k := by
      intro k
      have l := Real.log_le_sub_one_of_pos (div_pos (hq.1 k) (hp.1 k))
      rw [Real.log_div (hq.1 k).ne' (hp.1 k).ne'] at l
      have := mul_le_mul_of_nonneg_left l (hp.1 k).le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ (hp.1 k).ne'] at this
      exact this
    have s := Finset.sum_le_sum (s := Finset.univ) (fun k _ => this k)
    simp only [Finset.sum_sub_distrib] at s
    rw [hp.2, hq.2] at s
    linarith


end FuchsThesis.HonestExpert

