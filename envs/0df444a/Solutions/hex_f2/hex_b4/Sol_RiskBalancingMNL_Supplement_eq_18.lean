-- Prove2me | solution 1 for RiskBalancingMNL.Supplement.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:17:51.08963+00:00
-- url     : https://prove2.me/submissions/7fb41699-3138-43bc-aa3c-ab5f34540e54

import Mathlib
import Definitions.hex_56.hex_20.Def_RiskBalancingMNL_Supplement_AsymParams

open RiskBalancingMNL
open RiskBalancingMNL.Supplement

/-- **Eq. (18), the first-order condition of the asymmetric MNL problem**, Li & Webster,
*Optimizing Risk-balancing Return under Discrete Choice Models*, SSRN 3959428 (PDF of 2021-11-14),
§5.1, p.15: with `θ := (π/λ)² + 2 Σᵢ (mᵢ − π/λ)qᵢ/(b̂ᵢq₀)`,
`(mⱼ − 1/b̂ⱼ − π/λ)² = (1/b̂ⱼ)² + θ` for every product `j`.

Stated at every optimal markup vector `m` of problem (6) for `λ ∈ (0, 1)`, with `π`, `qᵢ`, `q₀`
and `θ` evaluated at `m`.

**Formalization Note** Optimality is over all of `ℝⁿ` under `π ≥ 0`. Assumption 1 (p.15) is not
assumed: the identity holds at every optimum. `λ > 0` because `π/λ` is undefined at `λ = 0`. -/
theorem solution {n : ℕ} (P : AsymParams n) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (m : Fin n → ℝ) (hm : P.IsOptimal lam m) (j : Fin n) :
    (m j - 1 / P.bHat j - P.profit m / lam) ^ 2 = (1 / P.bHat j) ^ 2 + P.theta lam m := by
      classical
      obtain ⟨hfeas, hopt⟩ := hm
      set E : Fin n → ℝ := P.attraction m with hE
      have hEpos : ∀ i, 0 < E i := fun i => Real.exp_pos _
      set D : ℝ := ∑ i, E i + 1 with hD
      have hDpos : 0 < D := by
        have : 0 ≤ ∑ i, E i := Finset.sum_nonneg (fun i _ => (hEpos i).le)
        linarith
      have hshare : ∀ i, P.share m i = E i / D := fun i => rfl
      have hq0 : P.noPurchase m = 1 / D := by
        show 1 / (1 + ∑ i, E i) = 1 / (∑ i, E i + 1); rw [add_comm]
      set π := P.profit m with hπ
      set g := P.spread m with hg
      have hπeq : π = ∑ i, m i * (E i / D) := by simp only [hπ, AsymParams.profit, hshare]
      have hgeq : g = ∑ i, m i ^ 2 * (E i / D) := by simp only [hg, AsymParams.spread, hshare]
      have hb := P.hb
      have hFOC : ∀ k, 2 * π * (1 - P.bHat k * m k + P.bHat k * π)
          - lam * (2 * m k - P.bHat k * m k ^ 2 + P.bHat k * g) = 0 := by
        intro k
        rcases hfeas.lt_or_eq with hpos | hzero
        · -- interior case
          set δ : Fin n → ℝ := fun i => if i = k then 1 else 0 with hδ
          set mt : ℝ → Fin n → ℝ := fun t i => m i + t * δ i with hmt
          set A : Fin n → ℝ → ℝ := fun i t =>
            Real.exp (P.aHat i - P.bHat i * P.c i - P.bHat i * (m i + t * δ i)) with hA
          have hA0 : ∀ i, A i 0 = E i := by
            intro i; simp [hA, hE, AsymParams.attraction]
          have hAd : ∀ i, HasDerivAt (A i) (E i * (-(P.bHat i * δ i))) 0 := by
            intro i
            have h1 : HasDerivAt (fun t : ℝ => P.aHat i - P.bHat i * P.c i - P.bHat i * (m i + t * δ i))
                (-(P.bHat i * (1 * δ i))) 0 :=
              (((hasDerivAt_id (0:ℝ)).mul_const (δ i)).const_add (m i) |>.const_mul (P.bHat i)).const_sub _
            have h2 := h1.exp
            rw [← hA0 i]
            convert h2 using 1
            ring
          set N : ℝ → ℝ := fun t => ∑ i, (m i + t * δ i) * A i t with hN
          set G : ℝ → ℝ := fun t => ∑ i, (m i + t * δ i) ^ 2 * A i t with hG
          set Dt : ℝ → ℝ := fun t => ∑ i, A i t + 1 with hDt
          have hDt0 : Dt 0 = D := by simp [hDt, hA0, hD]
          have hN0 : N 0 = π * D := by
            rw [hπeq, Finset.sum_mul]; simp only [hN, hA0]
            refine Finset.sum_congr rfl (fun i _ => ?_); field_simp; ring
          have hG0 : G 0 = g * D := by
            rw [hgeq, Finset.sum_mul]; simp only [hG, hA0]
            refine Finset.sum_congr rfl (fun i _ => ?_); field_simp; ring
          have hδsum : ∀ X : Fin n → ℝ, ∑ i, δ i * X i = X k := by
            intro X; simp [hδ]
          have hNd : HasDerivAt N (E k * (1 - P.bHat k * m k)) 0 := by
            have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
              (((hasDerivAt_id (0:ℝ)).mul_const (δ i)).const_add (m i)).mul (hAd i))
            have heq : (fun y => ∑ i, ((fun x => m i + id x * δ i) * A i) y) = N := by
              funext y; simp only [hN, Pi.mul_apply, id]
            rw [heq] at this
            refine this.congr_deriv ?_
            rw [show E k * (1 - P.bHat k * m k) = ∑ i, δ i * (E i * (1 - P.bHat i * m i)) from
              (hδsum (fun i => E i * (1 - P.bHat i * m i))).symm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hδ2 : δ i * δ i = δ i := by simp only [hδ]; split_ifs <;> norm_num
            simp only [id, hA0]
            ring
          have hGd : HasDerivAt G (E k * (2 * m k - P.bHat k * m k ^ 2)) 0 := by
            have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
              ((((hasDerivAt_id (0:ℝ)).mul_const (δ i)).const_add (m i)).pow 2).mul (hAd i))
            have heq : (fun y => ∑ i, (((fun x => m i + id x * δ i) ^ 2) * A i) y) = G := by
              funext y; simp only [hG, Pi.mul_apply, Pi.pow_apply, id]
            rw [heq] at this
            refine this.congr_deriv ?_
            rw [show E k * (2 * m k - P.bHat k * m k ^ 2) = ∑ i, δ i * (E i * (2 * m i - P.bHat i * m i ^ 2)) from
              (hδsum (fun i => E i * (2 * m i - P.bHat i * m i ^ 2))).symm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hδ2 : δ i * δ i = δ i := by simp only [hδ]; split_ifs <;> norm_num
            simp only [id, hA0]
            norm_num
            ring
          have hDd : HasDerivAt Dt (E k * (-(P.bHat k))) 0 := by
            have := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hAd i)).add_const 1
            refine this.congr_deriv ?_
            rw [show E k * (-(P.bHat k)) = ∑ i, δ i * (E i * (-(P.bHat i))) from (hδsum (fun i => E i * (-(P.bHat i)))).symm]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            ring
          have hprof : ∀ t, P.profit (mt t) = N t / Dt t := by
            intro t
            simp only [AsymParams.profit, AsymParams.share, FlagshipMEA.Monopoly.logitShare,
              AsymParams.attraction, hN, hDt, hA, hmt, Finset.sum_div]
            refine Finset.sum_congr rfl (fun i _ => ?_); ring
          have hspr : ∀ t, P.spread (mt t) = G t / Dt t := by
            intro t
            simp only [AsymParams.spread, AsymParams.share, FlagshipMEA.Monopoly.logitShare,
              AsymParams.attraction, hG, hDt, hA, hmt, Finset.sum_div]
            refine Finset.sum_congr rfl (fun i _ => ?_); ring
          have hDt0ne : Dt 0 ≠ 0 := by rw [hDt0]; exact hDpos.ne'
          have hπd := hNd.div hDd hDt0ne
          have hgd := hGd.div hDd hDt0ne
          have hfd := (hπd.pow 2).sub (hgd.const_mul lam)
          have hmt0 : mt 0 = m := by funext i; simp [hmt]
          have hloc : IsLocalMax (fun t => (N t / Dt t) ^ 2 - lam * (G t / Dt t)) 0 := by
            have hcont : ContinuousAt (fun t => N t / Dt t) 0 := hπd.continuousAt
            have hev : ∀ᶠ t in nhds (0:ℝ), 0 < N t / Dt t := by
              have : N 0 / Dt 0 = π := by rw [hN0, hDt0]; field_simp
              have h0 : (0:ℝ) < N 0 / Dt 0 := by rw [this]; exact hpos
              exact hcont.eventually (isOpen_Ioi.mem_nhds h0)
            filter_upwards [hev] with t ht
            have := hopt (mt t) (by rw [AsymParams.Feasible, hprof]; exact ht.le)
            have h2 : P.objective lam (mt t) ≤ P.objective lam (mt 0) := hmt0 ▸ this
            simpa only [AsymParams.objective, hprof, hspr] using h2
          have hzero := hloc.hasDerivAt_eq_zero hfd
          simp only [Pi.div_apply] at hzero
          rw [hN0, hG0, hDt0] at hzero
          have hEk := hEpos k
          have hbk := hb k
          have key : E k / D * (2 * π * (1 - P.bHat k * m k + P.bHat k * π)
              - lam * (2 * m k - P.bHat k * m k ^ 2 + P.bHat k * g)) = 0 := by
            rw [← hzero]; field_simp; ring
          rcases mul_eq_zero.1 key with h | h
          · exact absurd h (div_pos hEk hDpos).ne'
          · exact h
        · have hπ0 : π = 0 := hzero.symm
          have hgnn : 0 ≤ g := by
            rw [hgeq]
            exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (div_pos (hEpos i) hDpos).le)
          have h0 := hopt 0 (by simp [AsymParams.Feasible, AsymParams.profit])
          have hobj0 : P.objective lam 0 = 0 := by
            simp [AsymParams.objective, AsymParams.profit, AsymParams.spread]
          have hobjm : P.objective lam m = π ^ 2 - lam * g := rfl
          rw [hobj0, hobjm, hπ0] at h0
          have hg0 : g = 0 := by nlinarith
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
            mul_nonneg (sq_nonneg (m i)) (div_pos (hEpos i) hDpos).le)).1 (hgeq ▸ hg0) k
            (Finset.mem_univ k)
          have hmk : m k = 0 := by
            rcases mul_eq_zero.1 hall with h | h
            · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
            · exact absurd h (div_pos (hEpos k) hDpos).ne'
          rw [hπ0, hg0, hmk]; ring
      have hterm : ∀ i, (m i - π / lam) * P.share m i / (P.bHat i * P.noPurchase m)
          = (m i ^ 2 * (E i / D) - 2 * π / lam * (m i * (E i / D)) + (2 * π ^ 2 / lam - g) * (E i / D))
            / (2 * (1 / D)) := by
        intro i
        have hbi := hb i
        rw [hshare, hq0]
        field_simp
        linear_combination (-E i) * hFOC i
      have hQ : ∑ i, E i / D = 1 - 1 / D := by
        rw [← Finset.sum_div]; field_simp; rw [hD]; ring
      have hX : ∑ i, (m i - π / lam) * P.share m i / (P.bHat i * P.noPurchase m)
          = (g - 2 * π ^ 2 / lam) / 2 := by
        rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hgeq, ← hπeq, hQ]
        field_simp
        ring
      rw [AsymParams.theta, hX]
      have hbj := hb j
      field_simp
      linear_combination (P.bHat j * lam) * hFOC j
