-- Prove2me | solution 1 for AccelNewtonDinkelbach.Supplement.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:47:52.446488+00:00
-- url     : https://prove2.me/submissions/5385df75-1911-450f-bbc4-0140a945802c

import Mathlib
import Definitions.hex_10.hex_99.Def_AccelNewtonDinkelbach_Supplement_M2VPIFractional

open AccelNewtonDinkelbach
open AccelNewtonDinkelbach.Supplement

set_option autoImplicit false

/-- **Lemma 4.4 (unboundedness test for `(F_u)`).**
Dadush, Koh, Natura, Végh, arXiv:2004.08634v4, Lemma 4.4, p.12. -/
theorem solution {n m : ℕ} (M : M2VPI n m) (A : Fin m → Prop) (u : Fin n)
    (x : Fin m → ℝ) (hx : M.FuFeasible A u x)
    (δbar : ℝ) (hδbar : δbar = M.flowCost A x / M.denominator A u x)
    (htest : M.paramF A u δbar = ⊥ ∨
      ∃ xbar : Fin m → ℝ, M.InD A u xbar ∧ M.denominator A u xbar ≤ 0 ∧
        M.paramF A u δbar =
          ((M.flowCost A xbar - δbar * M.denominator A u xbar : ℝ) : EReal) ∧
        M.flowCost A xbar - δbar * M.denominator A u xbar < 0) :
    M.fuValue A u = ⊥ := by
      have hout : ∀ (α β : ℝ) (y z : Fin m → ℝ) (v : Fin n),
          M.outgoingMass A (fun e => α * y e + β * z e) v
            = α * M.outgoingMass A y v + β * M.outgoingMass A z v := by
        intro α β y z v
        simp only [M2VPI.outgoingMass, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      have hin : ∀ (α β : ℝ) (y z : Fin m → ℝ) (v : Fin n),
          M.incomingGainMass A (fun e => α * y e + β * z e) v
            = α * M.incomingGainMass A y v + β * M.incomingGainMass A z v := by
        intro α β y z v
        simp only [M2VPI.incomingGainMass, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      have hcost : ∀ (α β : ℝ) (y z : Fin m → ℝ),
          M.flowCost A (fun e => α * y e + β * z e)
            = α * M.flowCost A y + β * M.flowCost A z := by
        intro α β y z
        simp only [M2VPI.flowCost, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> ring
      have hden : ∀ (α β : ℝ) (y z : Fin m → ℝ), α + β = 1 →
          M.denominator A u (fun e => α * y e + β * z e)
            = α * M.denominator A u y + β * M.denominator A u z := by
        intro α β y z hab
        simp only [M2VPI.denominator, hin]
        have : α = 1 - β := by linarith
        subst this; ring
      have hD : ∀ (α β : ℝ) (y z : Fin m → ℝ), 0 ≤ α → 0 ≤ β → α + β = 1 →
          M.InD A u y → M.InD A u z → M.InD A u (fun e => α * y e + β * z e) := by
        intro α β y z ha hb hab hy hz
        refine ⟨fun e => ?_, ?_, fun v hv => ?_⟩
        · have := hy.1 e; have := hz.1 e; positivity
        · rw [hout, hy.2.1, hz.2.1]; linarith
        · have h1 := hy.2.2 v hv
          have h2 := hz.2.2 v hv
          simp only [M2VPI.netFlow] at h1 h2 ⊢
          rw [hout, hin]
          linear_combination α * h1 + β * h2
      have hd0 : 0 < M.denominator A u x := hx.2
      have hv0 : M.flowCost A x = δbar * M.denominator A u x := by
        rw [hδbar]; field_simp
      -- case 2 key
      have hcomb : ∀ x' : Fin m → ℝ, M.InD A u x' → M.denominator A u x' ≤ 0 →
          M.flowCost A x' - δbar * M.denominator A u x' < 0 →
          ∀ B : ℝ, ∃ z, M.FuFeasible A u z ∧ M.flowCost A z / M.denominator A u z < B := by
        intro x' hx' hd1 hv' B
        set d0 := M.denominator A u x with hd0def
        set d1 := M.denominator A u x' with hd1def
        set w := -(M.flowCost A x' - δbar * d1) with hw
        have hwpos : 0 < w := by linarith
        set k := |B - δbar| * (d0 - d1) with hk
        have hk0 : 0 ≤ k := by
          have : 0 ≤ d0 - d1 := by linarith
          positivity
        set ε := d0 * w / (2 * (w + k)) with hε
        have hεpos : 0 < ε := by positivity
        have hεw : ε * (w + k) = d0 * w / 2 := by
          rw [hε]; field_simp
        have hεlt : ε < d0 := by
          by_contra hcon
          push Not at hcon
          nlinarith
        have hdd : 0 < d0 - d1 := by linarith
        set β := (d0 - ε) / (d0 - d1) with hβ
        have hβd : β * (d0 - d1) = d0 - ε := by rw [hβ]; field_simp
        have hβ0 : 0 ≤ β := by
          rw [hβ]; apply div_nonneg <;> linarith
        have hβ1 : β ≤ 1 := by
          rw [hβ, div_le_one hdd]; linarith
        refine ⟨fun e => (1 - β) * x e + β * x' e, ⟨hD _ _ _ _ (by linarith) hβ0 (by ring) hx.1 hx',
          ?_⟩, ?_⟩
        · rw [hden _ _ _ _ (by ring)]
          nlinarith
        · have hdz : M.denominator A u (fun e => (1 - β) * x e + β * x' e) = ε := by
            rw [hden _ _ _ _ (by ring)]
            rw [← hd0def, ← hd1def]
            linarith
          rw [hdz, hcost, div_lt_iff₀ hεpos, hv0]
          have hcx' : M.flowCost A x' = δbar * d1 - w := by rw [hw]; ring
          rw [hcx']
          -- goal: (1-β)*(δ d0) + β*(δ d1 - w) < B ε
          have hlin : (1 - β) * (δbar * d0) + β * (δbar * d1 - w) = δbar * ε - β * w := by
            linear_combination (-δbar) * hβd
          rw [hlin]
          -- need -β w < (B - δ) ε
          have h1 : β * w * (d0 - d1) = (d0 - ε) * w := by rw [← hβd]; ring
          have h2 : -(k * ε) ≤ (B - δbar) * ε * (d0 - d1) := by
            rw [hk]
            have := neg_abs_le (B - δbar)
            nlinarith [mul_nonneg hεpos.le hdd.le]
          have h3 : k * ε < (d0 - ε) * w := by nlinarith
          have h4 : -(β * w) * (d0 - d1) < (B - δbar) * ε * (d0 - d1) := by nlinarith
          have h5 : -(β * w) < (B - δbar) * ε := lt_of_mul_lt_mul_right h4 hdd.le
          linarith
      have hkey : ∀ B : ℝ, ∃ z, M.FuFeasible A u z ∧ M.flowCost A z / M.denominator A u z < B := by
        intro B
        rcases htest with hbot | ⟨xbar, hxD, hxd, -, hxv⟩
        · set K := min (B - δbar) 0 with hK
          rw [M2VPI.paramF, sInf_eq_bot] at hbot
          obtain ⟨a, ⟨x', hx'D, rfl⟩, hlt⟩ := hbot (K : EReal) (EReal.bot_lt_coe K)
          rw [EReal.coe_lt_coe_iff] at hlt
          by_cases hd : M.denominator A u x' ≤ 0
          · exact hcomb x' hx'D hd (by linarith [min_le_right (B - δbar) 0]) B
          · push Not at hd
            refine ⟨x', ⟨hx'D, hd⟩, ?_⟩
            have hg : 0 ≤ M.incomingGainMass A x' u := by
              apply Finset.sum_nonneg
              intro e _
              split_ifs
              · exact mul_nonneg (M.gain_pos e).le (hx'D.1 e)
              · exact le_refl _
            have hd1 : M.denominator A u x' ≤ 1 := by
              simp only [M2VPI.denominator]; linarith
            rw [div_lt_iff₀ hd]
            rcases le_or_gt 0 (B - δbar) with h | h
            · have : K = 0 := by rw [hK]; exact min_eq_right h
              nlinarith
            · have : K = B - δbar := by rw [hK]; exact min_eq_left h.le
              nlinarith
        · exact hcomb xbar hxD hxd hxv B
      rw [M2VPI.fuValue, sInf_eq_bot]
      intro b hb
      induction b using EReal.rec with
      | bot => exact absurd hb (lt_irrefl _)
      | coe r =>
        obtain ⟨z, hz, hlt⟩ := hkey r
        exact ⟨_, ⟨z, hz, rfl⟩, EReal.coe_lt_coe_iff.mpr hlt⟩
      | top =>
        obtain ⟨z, hz, hlt⟩ := hkey 0
        exact ⟨_, ⟨z, hz, rfl⟩, EReal.coe_lt_top _⟩
