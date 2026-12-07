-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_A_16
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:32:56.553943+00:00
-- url     : https://prove2.me/submissions/605d2504-dd31-4071-aba1-8950f5cafd8a

import Mathlib
import Definitions.hex_07.hex_62.Def_SampleMechDesign_Supplement_vvcaBoost
import Definitions.hex_2c.hex_27.Def_SampleMechDesign_Supplement_SamplesSuffice

open SampleMechDesign
open SampleMechDesign.Supplement

/-- **Theorem A.16.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.34. For a class of
auctions `M`, let `N_M(ε, δ)` be the number of samples required to ensure that for any
distribution `D`, with probability at least `1 − δ` over a sample of that size, every auction in
`M` has average profit `ε`-close to expected profit. Then

1. if `M` is the set of AMAs or of λ-auctions, `N_M(ε, δ) ≥ (n^m − n)/2`;
2. if `M` is the set of VVCAs, `N_M(ε, δ) ≥ 2^m − 2`.

"`N_M(ε, δ) ≥ B`" is written as: every `N` for which `N` samples suffice (`SamplesSuffice`) has
`N ≥ B`.

**Formalization Note.**
* Zero cost, as in the constructions of Theorems A.17 and A.21, which ignore the cost (the paper's
  lower-bound instance; it gives no argument for other cost functions).
* The classes act on additive valuation vectors ("this holds even when the bidders' valuation
  functions are additive", p.36), and `SamplesSuffice` only asks for finitely supported
  distributions; both make the hypothesis weaker and the lower bound stronger.
* Every `ε > 0`, every `δ ∈ (0, 1)`, every tie-breaking rule `tb`.
* `1 ≤ n`: with no buyer every profit is `0` and no sample is needed, while `0^0 − 0 = 1` and
  `2^m − 2 > 0` for `m ≥ 2`. Part 2 is stated for every `n ≥ 1`, including `n = 1`, which the
  paper's two-bidder construction does not cover. -/
theorem solution {n m : ℕ} (hn : 1 ≤ n) (tb : BVal n m → Finset (Alloc n m) → Alloc n m)
    (htb : IsChoice tb) {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (N : ℕ) :
    (SamplesSuffice (amaAdditiveClass (fun _ => 0) tb) ε δ N →
        ((n : ℝ) ^ m - n) / 2 ≤ N) ∧
    (SamplesSuffice (lambdaAuctionClass (fun _ => 0) tb) ε δ N →
        ((n : ℝ) ^ m - n) / 2 ≤ N) ∧
    (SamplesSuffice (vvcaClass (fun _ => 0) tb) ε δ N → (2 : ℝ) ^ m - 2 ≤ N) := by
      classical
      -- generic: a class containing f with f a = -t, f b = 0, t large, never has N samples suffice
      have key : ∀ (F : Set (AVal n m → ℝ)) (f : AVal n m → ℝ) (a b : AVal n m) (t : ℝ),
          f ∈ F → f a = -t → f b = 0 → ε * ((N:ℝ) + 2) ^ 2 < t → ¬ SamplesSuffice F ε δ N := by
        intro F f a b t hfF hfa hfb ht hS
        have hN2 : (0:ℝ) < (N:ℝ) + 2 := by positivity
        set p : ℝ := 1 / ((N:ℝ) + 2) with hp
        have hp0 : 0 < p := by positivity
        have hp1 : p < 1 := by
          rw [hp, div_lt_one hN2]; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
        let D : MeasureTheory.Measure (AVal n m) :=
          ENNReal.ofReal p • MeasureTheory.Measure.dirac a +
            ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac b
        haveI hD : MeasureTheory.IsProbabilityMeasure D := by
          constructor
          simp only [D, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
            MeasureTheory.measure_univ, smul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_add hp0.le (by linarith)]
          simp
        have hsupp : ∃ s : Finset (AVal n m), D (↑s)ᶜ = 0 := by
          refine ⟨{a, b}, ?_⟩
          simp [D, MeasureTheory.Measure.dirac_apply]
        have hint : ∫ x, f x ∂D = p * f a + (1 - p) * f b := by
          have i1 : MeasureTheory.Integrable f (ENNReal.ofReal p • MeasureTheory.Measure.dirac a) :=
            (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)
          have i2 : MeasureTheory.Integrable f
              (ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac b) :=
            (MeasureTheory.integrable_dirac (by simp)).smul_measure (by simp)
          simp only [D]
          rw [MeasureTheory.integral_add_measure i1 i2, MeasureTheory.integral_smul_measure,
            MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
            MeasureTheory.integral_dirac]
          rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (by linarith)]
          simp [smul_eq_mul]
        have h1 := hS D hsupp
        have hsub : {S : Fin N → AVal n m | ∀ g ∈ F,
            |(1 / (N : ℝ)) * ∑ i, g (S i) - ∫ x, g x ∂D| ≤ ε} ⊆
            ⋃ i : Fin N, (Function.eval i) ⁻¹' ((↑({a, b} : Finset (AVal n m)) : Set (AVal n m))ᶜ) := by
          intro S hSmem
          by_contra hnot
          simp only [Set.mem_iUnion, Set.mem_preimage, Function.eval, Set.mem_compl_iff,
            Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
            not_exists, not_not] at hnot
          have hdev := hSmem f hfF
          rw [hint, hfa, hfb] at hdev
          have hsum : ∑ i, f (S i) = -t * ((Finset.univ.filter fun i => S i = a).card : ℝ) := by
            have : ∀ i, f (S i) = if S i = a then -t else 0 := by
              intro i
              rcases hnot i with h | h
              · simp [h, hfa]
              · by_cases h' : S i = a
                · simp [h', hfa]
                · rw [if_neg h', h, hfb]
            simp only [this]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul]
            ring
          rw [hsum] at hdev
          set k : ℝ := ((Finset.univ.filter fun i => S i = a).card : ℝ) with hk
          have hk0 : 0 ≤ k := Nat.cast_nonneg _
          rcases Nat.eq_zero_or_pos N with hN | hN
          · subst hN
            have : k = 0 := by simp [hk]
            rw [this] at hdev
            have htp : 0 < t := by nlinarith
            rw [abs_le] at hdev
            have hp2 : p = 1/2 := by rw [hp]; norm_num
            rw [hp2] at hdev
            norm_num at ht hdev
            nlinarith [hdev.1, hdev.2]
          · have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
            have hint1 : 1 ≤ |(N:ℝ) - k * ((N:ℝ) + 2)| := by
              by_cases hk1 : k = 0
              · rw [hk1]; simp; omega
              · have : 1 ≤ k := by
                  have : (1:ℕ) ≤ (Finset.univ.filter fun i => S i = a).card := by
                    rcases Nat.eq_zero_or_pos (Finset.univ.filter fun i => S i = a).card with h | h
                    · exfalso; apply hk1; rw [hk, h]; simp
                    · exact h
                  rw [hk]; exact_mod_cast this
                rw [abs_of_nonpos (by nlinarith)]
                nlinarith
            have heq : (1 / (N:ℝ)) * (-t * k) - (p * -t + (1 - p) * 0) =
                t * ((N:ℝ) - k * ((N:ℝ) + 2)) / ((N:ℝ) * ((N:ℝ) + 2)) := by
              rw [hp]; field_simp; ring
            rw [heq, abs_div, abs_mul, abs_of_pos (by nlinarith : (0:ℝ) < t),
              abs_of_pos (by positivity : (0:ℝ) < (N:ℝ) * ((N:ℝ) + 2)), div_le_iff₀ (by positivity)] at hdev
            have htp : 0 < t := by nlinarith
            have e1 := mul_le_mul_of_nonneg_left hint1 htp.le
            have e2 : ε * ((N:ℝ) * ((N:ℝ) + 2)) ≤ ε * ((N:ℝ) + 2) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ hε.le; nlinarith
            linarith
        have h2 : MeasureTheory.Measure.pi (fun _ : Fin N => D)
            (⋃ i : Fin N, (Function.eval i) ⁻¹' ((↑({a, b} : Finset (AVal n m)) : Set (AVal n m))ᶜ)) = 0 := by
          rw [MeasureTheory.measure_iUnion_null_iff]
          intro i
          exact MeasureTheory.Measure.pi_eval_preimage_null _ (by
            obtain ⟨s, hs⟩ := hsupp
            simp [D, MeasureTheory.Measure.dirac_apply])
        have h3 := le_trans h1 (le_trans (MeasureTheory.measure_mono hsub) h2.le)
        rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
        linarith
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
        have h2 : (0:ℝ) ≤ N := Nat.cast_nonneg N
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> norm_num <;> linarith
      have j0 : Fin n := ⟨0, hn⟩
      have i0 : Fin m := ⟨0, hm⟩
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε * ((N:ℝ) + 2) ^ 2 + 1 := ⟨_, rfl⟩
      have htp : 0 < t := by rw [ht]; positivity
      have hgap : ε * ((N:ℝ) + 2) ^ 2 < t := by linarith
      obtain ⟨cc, hcc⟩ : ∃ cc : Fin n → Finset (Fin m) → ℝ,
          cc = fun j q => if j = j0 ∧ q = {i0} then t else 0 := ⟨_, rfl⟩
      have hlam : ∀ Q : Alloc n m, vvcaBoost cc Q = if Q.bundle j0 = {i0} then t else 0 := by
        intro Q
        simp only [vvcaBoost, hcc]
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      have hlam0 : ∀ Q, 0 ≤ vvcaBoost cc Q := by
        intro Q; rw [hlam]; split_ifs <;> linarith
      have hlamt : ∀ Q, vvcaBoost cc Q ≤ t := by
        intro Q; rw [hlam]; split_ifs <;> linarith
      obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Alloc n m, Q1 = fun i => if i = i0 then some j0 else none := ⟨_, rfl⟩
      have hQ1b : ∀ j, Q1.bundle j = if j = j0 then {i0} else ∅ := by
        intro j
        ext i
        by_cases hj : j = j0
        · subst hj; by_cases hi : i = i0 <;> simp [Alloc.bundle, hQ1, hi]
        · by_cases hi : i = i0 <;> simp [Alloc.bundle, hQ1, hi, Ne.symm hj, hj]
      have hQ0b : ∀ j, Alloc.bundle (fun _ => none : Alloc n m) j = ∅ := by
        intro j; ext i; simp [Alloc.bundle]
      have hfa : amaProfit (fun _ => 0) tb (fun _ => 1) (vvcaBoost cc)
          (additiveVal (fun _ _ => 0 : AVal n m)) = -t := by
        set v0 := additiveVal (fun _ _ => 0 : AVal n m) with hv0
        have hv : ∀ j q, v0 j q = 0 := by intro j q; simp [hv0, additiveVal]
        have hsc : ∀ Q, amaScore (fun _ => 0) (fun _ => 1) (vvcaBoost cc) v0 Q = vvcaBoost cc Q := by
          intro Q; simp [amaScore, hv]
        have hscw : ∀ j Q, amaScoreWithout (fun _ => 0) j (fun _ => 1) (vvcaBoost cc) v0 Q =
            vvcaBoost cc Q := by
          intro j Q; simp [amaScoreWithout, hv]
        have hQ1l : vvcaBoost cc Q1 = t := by rw [hlam, hQ1b]; simp
        set Qs := amaAllocation (fun _ => 0) tb (fun _ => 1) (vvcaBoost cc) v0 with hQsdef
        have hmemA : Qs ∈ amaArgmax (fun _ => 0) (fun _ => 1) (vvcaBoost cc) v0 :=
          htb _ _ ⟨Q1, by simp [amaArgmax, hsc, hQ1l, hlamt]⟩
        simp only [amaArgmax, Finset.mem_filter, hsc] at hmemA
        have hQs : vvcaBoost cc Qs = t := le_antisymm (hlamt Qs) (hQ1l ▸ hmemA.2 Q1)
        have hW : ∀ j, amaWelfareWithout (fun _ => 0) j (fun _ => 1) (vvcaBoost cc) v0 =
            if j = j0 then 0 else t := by
          intro j
          unfold amaWelfareWithout
          apply le_antisymm
          · apply Finset.sup'_le
            intro Q hQ
            rw [hscw]
            simp only [Finset.mem_filter] at hQ
            split_ifs with hj
            · subst hj; rw [hlam, hQ.2]; simp
            · exact hlamt Q
          · split_ifs with hj
            · apply Finset.le_sup'_of_le _ (b := fun _ => none) (by simp [hQ0b])
              rw [hscw, hlam, hQ0b]; simp
            · apply Finset.le_sup'_of_le _ (b := Q1) (by simp [hQ1b, hj])
              rw [hscw, hQ1l]
        unfold amaProfit amaPayment
        rw [← hQsdef]
        simp only [hW, hscw, hQs]
        rw [Finset.sum_congr rfl (g := fun j => if j = j0 then -t else 0)
          (by intro j _; split_ifs <;> ring)]
        simp
      have hfb : amaProfit (fun _ => 0) tb (fun _ => 1) (vvcaBoost cc)
          (additiveVal (fun j i => if j = j0 ∧ i = i0 then -2 * t else 0 : AVal n m)) = 0 := by
        set vb := additiveVal (fun j i => if j = j0 ∧ i = i0 then -2 * t else 0 : AVal n m) with hvb0
        have hv : ∀ j q, vb j q = if j = j0 then (if i0 ∈ q then -2 * t else 0) else 0 := by
          intro j q
          simp only [hvb0, additiveVal]
          by_cases hj : j = j0
          · subst hj; simp [Finset.sum_ite_eq']
          · simp [hj]
        have hsc : ∀ Q, amaScore (fun _ => 0) (fun _ => 1) (vvcaBoost cc) vb Q =
            (if i0 ∈ Q.bundle j0 then -2 * t else 0) + vvcaBoost cc Q := by
          intro Q; simp [amaScore, hv]
        have hscw : ∀ j Q, amaScoreWithout (fun _ => 0) j (fun _ => 1) (vvcaBoost cc) vb Q =
            (if j = j0 then 0 else (if i0 ∈ Q.bundle j0 then -2 * t else 0)) + vvcaBoost cc Q := by
          intro j Q
          by_cases hj : j = j0
          · subst hj; simp [amaScoreWithout, hv]
          · simp [amaScoreWithout, hv, hj, Ne.symm hj]
        have hlamz : ∀ Q : Alloc n m, i0 ∉ Q.bundle j0 → vvcaBoost cc Q = 0 := by
          intro Q h
          rw [hlam, if_neg]
          intro e; rw [e] at h; exact h (Finset.mem_singleton_self i0)
        have hneg : ∀ Q : Alloc n m, (if i0 ∈ Q.bundle j0 then -2 * t else 0) + vvcaBoost cc Q ≤ 0 := by
          intro Q
          by_cases h : i0 ∈ Q.bundle j0
          · rw [if_pos h]; linarith [hlamt Q]
          · rw [if_neg h, hlamz Q h]; simp
        have hQ0v : (if i0 ∈ Alloc.bundle (fun _ => none : Alloc n m) j0 then -2 * t else 0) +
            vvcaBoost cc (fun _ => none) = 0 := by
          rw [hQ0b, hlamz _ (by rw [hQ0b]; simp)]; simp
        set Qs := amaAllocation (fun _ => 0) tb (fun _ => 1) (vvcaBoost cc) vb with hQsdef
        have hmemA : Qs ∈ amaArgmax (fun _ => 0) (fun _ => 1) (vvcaBoost cc) vb :=
          htb _ _ ⟨fun _ => none, by
            simp only [amaArgmax, Finset.mem_filter, hsc, Finset.mem_univ, true_and]
            intro Q'; rw [hQ0v]; exact hneg Q'⟩
        simp only [amaArgmax, Finset.mem_filter, hsc] at hmemA
        have h0 := hmemA.2 (fun _ => none)
        rw [hQ0v] at h0
        have hnot : i0 ∉ Qs.bundle j0 := by
          intro h
          rw [if_pos h] at h0
          linarith [hlamt Qs]
        have hQsl : vvcaBoost cc Qs = 0 := hlamz Qs hnot
        have hW : ∀ j, amaWelfareWithout (fun _ => 0) j (fun _ => 1) (vvcaBoost cc) vb = 0 := by
          intro j
          unfold amaWelfareWithout
          apply le_antisymm
          · apply Finset.sup'_le
            intro Q hQ
            rw [hscw]
            simp only [Finset.mem_filter] at hQ
            by_cases hj : j = j0
            · rw [if_pos hj]; subst hj; rw [hlamz Q (by rw [hQ.2]; simp)]; simp
            · rw [if_neg hj]; exact hneg Q
          · apply Finset.le_sup'_of_le _ (b := fun _ => none) (by simp [hQ0b])
            rw [hscw]
            by_cases hj : j = j0
            · rw [if_pos hj, hlamz _ (by rw [hQ0b]; simp)]; simp
            · rw [if_neg hj]; exact hQ0v.ge
        unfold amaProfit amaPayment
        rw [← hQsdef]
        simp only [hW, hscw, hQsl, if_neg hnot]
        simp
      have hmem := fun (F : Set (AVal n m → ℝ)) (hF : (fun v => amaProfit (fun _ => 0) tb (fun _ => 1)
          (vvcaBoost cc) (additiveVal v)) ∈ F) => key F _ (fun _ _ => 0)
          (fun j i => if j = j0 ∧ i = i0 then -2 * t else 0) t hF hfa hfb hgap
      refine ⟨fun h => (hmem _ ?_ h).elim, fun h => (hmem _ ?_ h).elim, fun h => (hmem _ ?_ h).elim⟩
      · exact ⟨fun _ => 1, vvcaBoost cc, ⟨fun _ => one_pos, hlam0⟩, rfl⟩
      · exact ⟨vvcaBoost cc, hlam0, rfl⟩
      · exact ⟨fun _ => 1, cc, ⟨fun _ => one_pos, hlam0⟩, rfl⟩
