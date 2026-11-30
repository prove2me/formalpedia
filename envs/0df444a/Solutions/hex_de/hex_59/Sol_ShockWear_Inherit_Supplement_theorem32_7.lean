-- Prove2me | solution 1 for ShockWear.Inherit.Supplement.theorem32_7
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:01.111278+00:00
-- url     : https://prove2.me/submissions/38da89c9-d2e4-4b61-b07c-ee1172b33179

import Mathlib
import Definitions.hex_4d.hex_46.Def_ShockWear_Inherit_Model

open ShockWear
open ShockWear.Inherit

open MeasureTheory
open scoped ENNReal

theorem solution (lam : ℝ) (hlam : 0 < lam) (P : ℕ → ℝ)
    (hP0 : P 0 ≤ 1) (hanti : Antitone P) (hnn : ∀ k, 0 ≤ P k)
    (hinc : ∀ j k, 1 ≤ j → j ≤ k →
      failProb P (j + 1) * failProb P k ≤ failProb P (k + 1) * failProb P j) :
    IsLogConvexDens (shockDens lam P) := by
      obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = failProb P (k + 1) := ⟨_, fun _ => rfl⟩
      have ha' : ∀ k, a k = P k - P (k + 1) := fun k => by rw [ha]; rfl
      have ha0 : ∀ k, 0 ≤ a k := fun k => by
        rw [ha']; exact sub_nonneg.mpr (hanti (Nat.le_succ k))
      have ha1 : ∀ k, a k ≤ 1 := fun k => by
        rw [ha']; have := hanti (Nat.zero_le k); have := hnn (k+1); linarith
      have hlc : ∀ j k, j ≤ k → a (j + 1) * a k ≤ a (k + 1) * a j := fun j k hjk => by
        have := hinc (j + 1) (k + 1) (by omega) (by omega)
        rw [ha, ha, ha, ha]; exact this
      -- zero structure
      have hcase : (∀ i, 0 < a i) ∨ (∀ i, a (i + 1) = 0) := by
        by_cases h : ∀ i, 0 < a i
        · exact Or.inl h
        · right
          push Not at h
          obtain ⟨i, hi⟩ := h
          have hi0 : a i = 0 := le_antisymm hi (ha0 i)
          have hsq : ∀ b : ℝ, 0 ≤ b → b * b ≤ 0 → b = 0 := fun b hb h => by nlinarith
          have h1 : a 1 = 0 := by
            have key : ∀ i, a (i + 1) = 0 → a 1 = 0 := by
              intro i
              induction i with
              | zero => intro h; exact h
              | succ i ih =>
                intro h
                apply ih
                have := hlc i (i + 1) (by omega)
                rw [h, zero_mul] at this
                exact hsq _ (ha0 _) this
            rcases i with _ | i
            · have := hlc 0 1 (by omega)
              rw [hi0, mul_zero] at this
              exact hsq _ (ha0 _) this
            · exact key i hi0
          intro i
          induction i with
          | zero => exact h1
          | succ i ih =>
            have := hlc (i + 1) (i + 2) (by omega)
            rw [ih, mul_zero] at this
            exact hsq _ (ha0 _) this
      have hC : ∀ n m k, m ≤ k → a (m + n) * a k ≤ a (k + n) * a m := by
        rcases hcase with hpos | hzero
        · intro n
          induction n with
          | zero => intro m k _; simp [mul_comm]
          | succ n ih =>
            intro m k hmk
            have h1 := hlc (m + n) (k + n) (by omega)
            have h2 := ih m k hmk
            have hp := hpos (k + n)
            have e : a (k + n) * (a (m + (n + 1)) * a k) ≤ a (k + n) * (a (k + (n + 1)) * a m) := by
              have h3 : a (m + n + 1) * a (k + n) * a k ≤ a (k + n + 1) * a (m + n) * a k :=
                mul_le_mul_of_nonneg_right h1 (ha0 k)
              have h4 : a (k + n + 1) * (a (m + n) * a k) ≤ a (k + n + 1) * (a (k + n) * a m) :=
                mul_le_mul_of_nonneg_left h2 (ha0 _)
              have e1 : m + (n + 1) = m + n + 1 := by omega
              have e2 : k + (n + 1) = k + n + 1 := by omega
              rw [e1, e2]
              nlinarith
            exact le_of_mul_le_mul_left e hp
        · intro n m k hmk
          rcases n with _ | n
          · simp [mul_comm]
          · rw [show m + (n + 1) = (m + n) + 1 by omega, hzero, zero_mul]
            exact mul_nonneg (ha0 _) (ha0 _)
      have hexp : ∀ z : ℝ, Summable (fun n : ℕ => z ^ n / (n.factorial : ℝ)) :=
        Real.summable_pow_div_factorial
      have hexp0 : ∀ z : ℝ, 0 ≤ z → ∀ n : ℕ, 0 ≤ z ^ n / (n.factorial : ℝ) := fun z hz n =>
        div_nonneg (pow_nonneg hz n) (Nat.cast_nonneg _)
      -- summability of coefficient series
      have hsumA : ∀ (c : ℕ → ℝ) (M : ℝ) (z : ℝ), 0 ≤ z → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ M) →
          Summable (fun k => c k * (z ^ k / (k.factorial : ℝ))) := by
        intro c M z hz hc hM
        refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hc k) (hexp0 z hz k))
          (fun k => mul_le_mul_of_nonneg_right (hM k) (hexp0 z hz k)) ((hexp z).mul_left M)
      -- the pairing lemma
      have hL : ∀ (A B : ℕ → ℝ) (u v : ℝ), 0 ≤ u → u ≤ v →
          Summable (fun k => A k * (u ^ k / (k.factorial : ℝ))) →
          Summable (fun k => A k * (v ^ k / (k.factorial : ℝ))) →
          Summable (fun k => B k * (u ^ k / (k.factorial : ℝ))) →
          Summable (fun k => B k * (v ^ k / (k.factorial : ℝ))) →
          (∀ m k, m ≤ k → B m * A k ≤ B k * A m) →
          (∑' m, B m * (u ^ m / (m.factorial : ℝ))) * (∑' k, A k * (v ^ k / (k.factorial : ℝ))) ≤
            (∑' m, B m * (v ^ m / (m.factorial : ℝ))) * (∑' k, A k * (u ^ k / (k.factorial : ℝ))) := by
        intro A B u v hu huv sAu sAv sBu sBv hBA
        have hv : 0 ≤ v := hu.trans huv
        have hpow : ∀ m k : ℕ, m ≤ k → u ^ k * v ^ m ≤ u ^ m * v ^ k := by
          intro m k hmk
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
          rw [pow_add, pow_add]
          have : u ^ d ≤ v ^ d := pow_le_pow_left₀ hu huv d
          have h0 : 0 ≤ u ^ m * v ^ m := mul_nonneg (pow_nonneg hu m) (pow_nonneg hv m)
          nlinarith
        have hfin : ∀ N : ℕ,
            (∑ m ∈ Finset.range N, B m * (u ^ m / (m.factorial : ℝ))) *
                (∑ k ∈ Finset.range N, A k * (v ^ k / (k.factorial : ℝ))) ≤
              (∑ m ∈ Finset.range N, B m * (v ^ m / (m.factorial : ℝ))) *
                (∑ k ∈ Finset.range N, A k * (u ^ k / (k.factorial : ℝ))) := by
          intro N
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
          set D : ℕ → ℕ → ℝ := fun m k =>
            B m * (v ^ m / (m.factorial : ℝ)) * (A k * (u ^ k / (k.factorial : ℝ))) -
              B k * (u ^ k / (k.factorial : ℝ)) * (A m * (v ^ m / (m.factorial : ℝ))) with hD
          have hswap : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
                B m * (u ^ m / (m.factorial : ℝ)) * (A k * (v ^ k / (k.factorial : ℝ))) =
              ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
                B k * (u ^ k / (k.factorial : ℝ)) * (A m * (v ^ m / (m.factorial : ℝ))) :=
            Finset.sum_comm
          have hdiff : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
                B m * (v ^ m / (m.factorial : ℝ)) * (A k * (u ^ k / (k.factorial : ℝ))) -
              ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
                B k * (u ^ k / (k.factorial : ℝ)) * (A m * (v ^ m / (m.factorial : ℝ))) =
              ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, D m k := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_sub_distrib]
          have hDsym : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, D m k =
              ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, D k m := Finset.sum_comm
          have hpair : ∀ m k, 0 ≤ D m k + D k m := by
            intro m k
            have e : D m k + D k m = (B m * A k - B k * A m) * (v ^ m * u ^ k - u ^ m * v ^ k) /
                ((m.factorial : ℝ) * (k.factorial : ℝ)) := by
              simp only [hD]
              field_simp
              ring
            rw [e]
            apply div_nonneg _ (by positivity)
            rcases le_total m k with hmk | hkm
            · apply mul_nonneg_of_nonpos_of_nonpos
              · linarith [hBA m k hmk]
              · have := hpow m k hmk; linarith
            · apply mul_nonneg
              · linarith [hBA k m hkm]
              · have := hpow k m hkm; linarith
          have h2 : 0 ≤ ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, D m k := by
            have : 0 ≤ ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, (D m k + D k m) :=
              Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun k _ => hpair m k
            have e : ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, (D m k + D k m) =
                ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, D m k +
                  ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, D k m := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← Finset.sum_add_distrib]
            linarith
          linarith
        exact le_of_tendsto_of_tendsto' (sBu.hasSum.tendsto_sum_nat.mul sAv.hasSum.tendsto_sum_nat)
          (sBv.hasSum.tendsto_sum_nat.mul sAu.hasSum.tendsto_sum_nat) hfin
      -- Taylor re-expansion
      have hTaylor : ∀ z y : ℝ, 0 ≤ z → 0 ≤ y →
          ∑' m, (∑' n, a (m + n) * (y ^ n / (n.factorial : ℝ))) * (z ^ m / (m.factorial : ℝ)) =
            ∑' k, a k * ((z + y) ^ k / (k.factorial : ℝ)) := by
        intro z y hz hy
        set F : ℕ × ℕ → ℝ := fun p =>
          a (p.1 + p.2) * (z ^ p.1 / (p.1.factorial : ℝ)) * (y ^ p.2 / (p.2.factorial : ℝ)) with hF
        have hFs : Summable F := by
          refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
            (Summable.mul_of_nonneg (hexp z) (hexp y) (hexp0 z hz) (hexp0 y hy))
          · exact mul_nonneg (mul_nonneg (ha0 _) (hexp0 z hz _)) (hexp0 y hy _)
          · have h1 := ha1 (p.1 + p.2)
            have h2 := hexp0 z hz p.1
            have h3 := hexp0 y hy p.2
            have h4 := mul_nonneg h2 h3
            simp only [hF]
            nlinarith
        have e1 : ∑' m, (∑' n, a (m + n) * (y ^ n / (n.factorial : ℝ))) * (z ^ m / (m.factorial : ℝ))
            = ∑' m, ∑' n, F (m, n) := by
          refine tsum_congr fun m => ?_
          rw [← tsum_mul_right]
          refine tsum_congr fun n => ?_
          simp only [hF]
          ring
        have e2 : ∑' p, F p = ∑' m, ∑' n, F (m, n) := hFs.tsum_prod
        have e3 : ∑' p, F p = ∑' k, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, F p := by
          rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq F]
          have hs : Summable (fun c => F (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd c)) :=
            (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).summable_iff.mpr hFs
          rw [hs.tsum_sigma]
          refine tsum_congr fun k => ?_
          exact Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal k) F
        have e4 : ∀ k, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, F p = a k * ((z + y) ^ k / (k.factorial : ℝ)) := by
          intro k
          rw [(Commute.all z y).add_pow' k, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          subst hp
          simp only [hF, nsmul_eq_mul]
          have hc : ((p.1 + p.2).factorial : ℝ) =
              ((p.1 + p.2).choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) := by
            rw [Nat.choose_symm_add]
            exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial p.1 p.2).symm
          rw [hc]
          have : (0 : ℝ) < ((p.1 + p.2).choose p.1 : ℝ) := by
            exact_mod_cast Nat.choose_pos (by omega)
          field_simp
        rw [e1, ← e2, e3]
        exact tsum_congr e4
      obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ z, G z = ∑' k, a k * (z ^ k / (k.factorial : ℝ)) :=
        ⟨_, fun _ => rfl⟩
      have hfG : ∀ t, shockDens lam P t = lam * Real.exp (-(lam * t)) * G (lam * t) := by
        intro t
        rw [hG]
        unfold shockDens
        rw [mul_assoc]
        congr 1
        rw [← tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [ha k]
        unfold ShockWear.CumDamage.poisW
        ring
      have key : ∀ u v y : ℝ, 0 ≤ u → u ≤ v → 0 ≤ y → G (u + y) * G v ≤ G (v + y) * G u := by
        intro u v y hu huv hy
        have hv := hu.trans huv
        set B : ℕ → ℝ := fun m => ∑' n, a (m + n) * (y ^ n / (n.factorial : ℝ)) with hB
        have hsm : ∀ m, Summable (fun n => a (m + n) * (y ^ n / (n.factorial : ℝ))) := fun m =>
          hsumA (fun n => a (m + n)) 1 y hy (fun n => ha0 _) (fun n => ha1 _)
        have hB0 : ∀ m, 0 ≤ B m := fun m => tsum_nonneg fun n => mul_nonneg (ha0 _) (hexp0 y hy n)
        have hBle : ∀ m, B m ≤ ∑' n, y ^ n / (n.factorial : ℝ) := fun m =>
          Summable.tsum_le_tsum (fun n => by
            have := ha1 (m + n); have := hexp0 y hy n; nlinarith) (hsm m) (hexp y)
        have hBA : ∀ m k, m ≤ k → B m * a k ≤ B k * a m := by
          intro m k hmk
          simp only [hB]
          rw [← tsum_mul_right, ← tsum_mul_right]
          refine Summable.tsum_le_tsum (fun n => ?_) ((hsm m).mul_right _) ((hsm k).mul_right _)
          have := hC n m k hmk
          have := hexp0 y hy n
          nlinarith
        have hT1 := hTaylor u y hu hy
        have hT2 := hTaylor v y hv hy
        simp only [hG]
        rw [← hT1, ← hT2]
        exact hL a B u v hu huv (hsumA a 1 u hu ha0 ha1) (hsumA a 1 v hv ha0 ha1)
          (hsumA B _ u hu hB0 hBle) (hsumA B _ v hv hB0 hBle) hBA
      intro x hx s t hs hst
      rw [hfG, hfG, hfG, hfG]
      have hk := key (lam * s) (lam * t) (lam * x) (by positivity)
        (mul_le_mul_of_nonneg_left hst hlam.le) (by positivity)
      have e1 : lam * (x + s) = lam * s + lam * x := by ring
      have e2 : lam * (x + t) = lam * t + lam * x := by ring
      rw [e1, e2]
      have hE : Real.exp (-(lam * s + lam * x)) * Real.exp (-(lam * t)) =
          Real.exp (-(lam * t + lam * x)) * Real.exp (-(lam * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have hK : 0 ≤ lam * lam * (Real.exp (-(lam * s + lam * x)) * Real.exp (-(lam * t))) := by
        positivity
      calc lam * Real.exp (-(lam * s + lam * x)) * G (lam * s + lam * x) *
            (lam * Real.exp (-(lam * t)) * G (lam * t))
            = lam * lam * (Real.exp (-(lam * s + lam * x)) * Real.exp (-(lam * t))) *
              (G (lam * s + lam * x) * G (lam * t)) := by ring
        _ ≤ lam * lam * (Real.exp (-(lam * s + lam * x)) * Real.exp (-(lam * t))) *
              (G (lam * t + lam * x) * G (lam * s)) := mul_le_mul_of_nonneg_left hk hK
        _ = lam * Real.exp (-(lam * t + lam * x)) * G (lam * t + lam * x) *
            (lam * Real.exp (-(lam * s)) * G (lam * s)) := by rw [hE]; ring
