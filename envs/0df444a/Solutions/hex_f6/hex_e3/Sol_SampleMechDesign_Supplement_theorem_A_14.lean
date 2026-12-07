-- Prove2me | solution 1 for SampleMechDesign.Supplement.theorem_A_14
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:32:43.264098+00:00
-- url     : https://prove2.me/submissions/0f4d939c-7ba0-4dac-8408-0843c55811f3

import Mathlib
import Definitions.hex_09.hex_7c.Def_FoundationsML_Regression_Shatters
import Definitions.hex_81.hex_79.Def_SampleMechDesign_Supplement_mbaProfit

open SampleMechDesign
open SampleMechDesign.Supplement

open FoundationsML.Regression

/-- **Theorem A.14.** Balcan, Sandholm, Vitercik, arXiv:1705.00243v6, p.32. Let `M` be the class
of mixed bundling auctions. Then `Pdim(M) = 2`. The two halves are:

1. (upper bound) for all `n`, `m`, every cost function and every tie-breaking rule, no `N`-tuple of
   valuation vectors with `N > 2` is shattered by the MBAs;
2. (lower bound) for `n ≥ 2` buyers, `m ≥ 2` items and zero cost, for every tie-breaking rule some
   pair of valuation vectors is shattered.

Shattering is Definition 3.6 (the published `Shatters`: labels `profit > z` versus `profit ≤ z`).

**Formalization Note.**
* Zero cost in the lower bound is the proof's own choice ("let the cost function be 0"): a lower
  bound is witnessed by one instance, and the paper gives no argument for other cost functions.
* `n ≥ 2` and `m ≥ 2` are needed: the construction names buyers 1 and 2, and with `m = 1` (where
  `⌊m/2⌋ = 0`) or with one buyer, at zero cost, every MBA profit is non-increasing in `γ`, so no
  pair is shattered and the pseudo-dimension is at most `1`.
* The valuations are arbitrary functions on bundles (the construction is not additive). -/
theorem solution :
    (∀ (n m : ℕ) (c : Bundles n m → ℝ) (tb : BVal n m → Finset (Alloc n m) → Alloc n m),
      IsChoice tb → ∀ (N : ℕ) (z : Fin N → BVal n m), Shatters (mbaClass c tb) z → N ≤ 2) ∧
    (∀ n m : ℕ, 2 ≤ n → 2 ≤ m → ∀ tb : BVal n m → Finset (Alloc n m) → Alloc n m,
      IsChoice tb → ∃ z : Fin 2 → BVal n m, Shatters (mbaClass (fun _ => 0) tb) z) := by
        have hsw : ∀ {n m : ℕ} (c : Bundles n m → ℝ) (j : Fin n) (lam : Alloc n m → ℝ) (v : BVal n m)
            (Q : Alloc n m), amaScoreWithout c j (fun _ => (1:ℝ)) lam v Q
              = amaScore c (fun _ => (1:ℝ)) lam v Q - v j (Q.bundle j) := by
          intro n m c j lam v Q
          unfold amaScoreWithout amaScore
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          ring
        have hprof : ∀ {n m : ℕ} (c : Bundles n m → ℝ)
            (tb : BVal n m → Finset (Alloc n m) → Alloc n m) (γ : ℝ) (v : BVal n m),
            mbaProfit c tb γ v = ∑ j, amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost γ) v
              - (n:ℝ) * amaScore c (fun _ => (1:ℝ)) (mbaBoost γ) v
                  (amaAllocation c tb (fun _ => (1:ℝ)) (mbaBoost γ) v)
              + amaScore c (fun _ => (1:ℝ)) (mbaBoost γ) v
                  (amaAllocation c tb (fun _ => (1:ℝ)) (mbaBoost γ) v)
              - mbaBoost γ (amaAllocation c tb (fun _ => (1:ℝ)) (mbaBoost γ) v) := by
          intro n m c tb γ v
          unfold mbaProfit amaProfit amaPayment
          simp only [hsw, div_one, one_mul]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          unfold amaScore
          simp only [one_mul]
          ring
        have hmax : ∀ {n m : ℕ} (c : Bundles n m → ℝ)
            (tb : BVal n m → Finset (Alloc n m) → Alloc n m), IsChoice tb →
            ∀ (lam : Alloc n m → ℝ) (v : BVal n m) (Q' : Alloc n m),
            amaScore c (fun _ => (1:ℝ)) lam v Q' ≤
              amaScore c (fun _ => (1:ℝ)) lam v (amaAllocation c tb (fun _ => (1:ℝ)) lam v) := by
          intro n m c tb htb lam v Q'
          have hne : (amaArgmax c (fun _ => (1:ℝ)) lam v).Nonempty := by
            obtain ⟨Q0, -, hQ0⟩ := Finset.exists_max_image (Finset.univ : Finset (Alloc n m))
              (amaScore c (fun _ => (1:ℝ)) lam v) Finset.univ_nonempty
            exact ⟨Q0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun Q'' => hQ0 Q'' (Finset.mem_univ _)⟩⟩
          have := htb v _ hne
          unfold amaArgmax at this
          exact (Finset.mem_filter.1 this).2 Q'
        have hsc : ∀ {n m : ℕ} (c : Bundles n m → ℝ) (γ : ℝ) (v : BVal n m) (Q : Alloc n m),
            amaScore c (fun _ => (1:ℝ)) (mbaBoost γ) v Q
              = amaScore c (fun _ => (1:ℝ)) (mbaBoost 0) v Q + mbaBoost γ Q := by
          intro n m c γ v Q
          unfold amaScore
          have : mbaBoost (0:ℝ) Q = 0 := by unfold mbaBoost; split_ifs <;> rfl
          rw [this]; ring
        have hbA : ∀ {n m : ℕ} (γ : ℝ) (Q : Alloc n m), (∃ j, Q.bundle j = Finset.univ) →
            mbaBoost γ Q = γ := by
          intro n m γ Q h; unfold mbaBoost; rw [if_pos h]
        have hbB : ∀ {n m : ℕ} (γ : ℝ) (Q : Alloc n m), ¬ (∃ j, Q.bundle j = Finset.univ) →
            mbaBoost γ Q = 0 := by
          intro n m γ Q h; unfold mbaBoost; rw [if_neg h]
        have hW : ∀ {n m : ℕ} (c : Bundles n m → ℝ) (j : Fin n) (v : BVal n m) (x y : ℝ), x ≤ y →
            amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost x) v
              ≤ amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost y) v ∧
            amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost y) v
              ≤ amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost x) v + (y - x) := by
          intro n m c j v x y hxy
          have h1 : ∀ Q, amaScoreWithout c j (fun _ => (1:ℝ)) (mbaBoost x) v Q
              ≤ amaScoreWithout c j (fun _ => (1:ℝ)) (mbaBoost y) v Q := by
            intro Q; unfold amaScoreWithout mbaBoost; split_ifs <;> linarith
          have h2 : ∀ Q, amaScoreWithout c j (fun _ => (1:ℝ)) (mbaBoost y) v Q
              ≤ amaScoreWithout c j (fun _ => (1:ℝ)) (mbaBoost x) v Q + (y - x) := by
            intro Q; unfold amaScoreWithout mbaBoost; split_ifs <;> linarith
          unfold amaWelfareWithout
          constructor
          · apply Finset.sup'_le
            intro Q hQ
            exact (h1 Q).trans (Finset.le_sup' _ hQ)
          · apply Finset.sup'_le
            intro Q hQ
            have := Finset.le_sup' (amaScoreWithout c j (fun _ => (1:ℝ)) (mbaBoost x) v) hQ
            linarith [h2 Q]
        have hQC : ∀ {n m : ℕ} (c : Bundles n m → ℝ)
            (tb : BVal n m → Finset (Alloc n m) → Alloc n m), IsChoice tb →
            ∀ (v : BVal n m) (x y w : ℝ), x < y → y < w →
            mbaProfit c tb x v ≤ mbaProfit c tb y v ∨ mbaProfit c tb w v ≤ mbaProfit c tb y v := by
          intro n m c tb htb v x y w hxy hyw
          have mx := hmax c tb htb (mbaBoost x) v
          have my := hmax c tb htb (mbaBoost y) v
          have mw := hmax c tb htb (mbaBoost w) v
          rw [hprof c tb x v, hprof c tb y v, hprof c tb w v]
          simp only [hsc c x v, hsc c y v, hsc c w v] at mx my mw ⊢
          set Qx := amaAllocation c tb (fun _ => (1:ℝ)) (mbaBoost x) v
          set Qy := amaAllocation c tb (fun _ => (1:ℝ)) (mbaBoost y) v
          set Qw := amaAllocation c tb (fun _ => (1:ℝ)) (mbaBoost w) v
          set S := amaScore c (fun _ => (1:ℝ)) (mbaBoost 0) v
          by_cases hA : ∃ j, Qy.bundle j = Finset.univ
          · right
            have e1 := hbA y Qy hA
            have e2 := hbA w Qy hA
            have hAw : ∃ j, Qw.bundle j = Finset.univ := by
              by_contra hB
              have := mw Qy
              have := my Qw
              rw [hbB w Qw hB] at *
              rw [hbB y Qw hB] at *
              linarith
            have e3 := hbA w Qw hAw
            have e4 := hbA y Qw hAw
            have h5 := mw Qy
            have h6 := my Qw
            rw [e1, e2, e3, e4] at *
            have hSe : S Qw = S Qy := by linarith
            rw [hSe]
            have hsum : ∑ j, amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost w) v
                ≤ ∑ j, amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost y) v + n * (w - y) := by
              calc _ ≤ ∑ j : Fin n, (amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost y) v + (w - y)) :=
                    Finset.sum_le_sum (fun j _ => (hW c j v y w hyw.le).2)
                _ = _ := by simp [Finset.sum_add_distrib]; ring
            have q1 : (n:ℝ) * (S Qy + w) = n * S Qy + n * w := by ring
            have q2 : (n:ℝ) * (S Qy + y) = n * S Qy + n * y := by ring
            have q3 : (n:ℝ) * (w - y) = n * w - n * y := by ring
            linarith
          · left
            have e1 := hbB y Qy hA
            have e2 := hbB x Qy hA
            have hAx : ¬ ∃ j, Qx.bundle j = Finset.univ := by
              intro hAx
              have := mx Qy
              have := my Qx
              rw [hbA x Qx hAx] at *
              rw [hbA y Qx hAx] at *
              rw [e1, e2] at *
              linarith
            have e3 := hbB x Qx hAx
            have e4 := hbB y Qx hAx
            have h5 := mx Qy
            have h6 := my Qx
            rw [e1, e2, e3, e4] at *
            have hSe : S Qx = S Qy := by linarith
            rw [hSe]
            have hsum : ∑ j, amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost x) v
                ≤ ∑ j, amaWelfareWithout c j (fun _ => (1:ℝ)) (mbaBoost y) v :=
              Finset.sum_le_sum (fun j _ => (hW c j v x y hxy.le).1)
            linarith
        constructor
        · intro n m c tb htb N z hz
          by_contra hN
          push Not at hN
          obtain ⟨t, ht⟩ := hz
          have hex : ∀ b : Fin N → Bool, ∃ γ : ℝ, ∀ i, b i = true ↔ t i < mbaProfit c tb γ (z i) := by
            intro b
            obtain ⟨g, ⟨γ, -, rfl⟩, hgb⟩ := ht b
            exact ⟨γ, hgb⟩
          choose γ hγ using hex
          let e : Fin N → (Fin N → Bool) := fun k i => decide (i = k)
          let d : Fin N → Fin N → (Fin N → Bool) := fun i l x => decide (x = i ∨ x = l)
          have key : ∀ i k l : Fin N, i ≠ k → l ≠ k → γ (e i) < γ (e k) → γ (e k) < γ (e l) →
              False := by
            intro i k l hik hlk h1 h2
            have fx : t i < mbaProfit c tb (γ (e i)) (z i) := (hγ (e i) i).1 (by simp [e])
            have fyi : mbaProfit c tb (γ (e k)) (z i) ≤ t i := by
              apply not_lt.1; intro h
              have := (hγ (e k) i).2 h
              simp [e] at this; exact hik this
            have fyl : mbaProfit c tb (γ (e k)) (z l) ≤ t l := by
              apply not_lt.1; intro h
              have := (hγ (e k) l).2 h
              simp [e] at this; exact hlk this
            have fyk : t k < mbaProfit c tb (γ (e k)) (z k) := (hγ (e k) k).1 (by simp [e])
            have fw : t l < mbaProfit c tb (γ (e l)) (z l) := (hγ (e l) l).1 (by simp [e])
            have fui : t i < mbaProfit c tb (γ (d i l)) (z i) := (hγ (d i l) i).1 (by simp [d])
            have ful : t l < mbaProfit c tb (γ (d i l)) (z l) := (hγ (d i l) l).1 (by simp [d])
            have fuk : mbaProfit c tb (γ (d i l)) (z k) ≤ t k := by
              apply not_lt.1; intro h
              have := (hγ (d i l) k).2 h
              simp [d] at this
              rcases this with h' | h'
              · exact hik h'.symm
              · exact hlk h'.symm
            rcases lt_trichotomy (γ (d i l)) (γ (e k)) with h | h | h
            · rcases hQC c tb htb (z l) _ _ _ h h2 with h' | h' <;> linarith
            · rw [h] at fuk; linarith
            · rcases hQC c tb htb (z i) _ _ _ h1 h with h' | h' <;> linarith
          have hdist : ∀ i k : Fin N, i ≠ k → γ (e i) ≠ γ (e k) := by
            intro i k hik h
            have fx : t i < mbaProfit c tb (γ (e i)) (z i) := (hγ (e i) i).1 (by simp [e])
            rw [h] at fx
            have := (hγ (e k) i).2 fx
            simp [e] at this; exact hik this
          let k0 : Fin N := ⟨0, by omega⟩
          let k1 : Fin N := ⟨1, by omega⟩
          let k2 : Fin N := ⟨2, by omega⟩
          have h01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
          have h02 : k0 ≠ k2 := by simp [k0, k2, Fin.ext_iff]
          have h12 : k1 ≠ k2 := by simp [k1, k2, Fin.ext_iff]
          rcases lt_or_gt_of_ne (hdist _ _ h01) with a | a <;>
          rcases lt_or_gt_of_ne (hdist _ _ h12) with b | b <;>
          rcases lt_or_gt_of_ne (hdist _ _ h02) with c' | c'
          all_goals first
            | exact key _ _ _ h01 h12.symm a b
            | exact key _ _ _ h02 h12 c' b
            | exact key _ _ _ h02.symm h01.symm c' a
            | exact key _ _ _ h01.symm h02.symm a c'
            | exact key _ _ _ h12 h02 b c'
            | exact key _ _ _ h12.symm h01 b a
        · intro n m hn hm tb htb
          let b0 : Fin n := ⟨0, by omega⟩
          let b1 : Fin n := ⟨1, by omega⟩
          let i0 : Fin m := ⟨0, by omega⟩
          let i1 : Fin m := ⟨1, by omega⟩
          have hb : b0 ≠ b1 := by simp [b0, b1, Fin.ext_iff]
          have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          let V : ℝ → BVal n m := fun p j T => if j = b0 then (if i0 ∈ T ∧ i1 ∉ T then p else 0)
            else if j = b1 then (if i1 ∈ T ∧ i0 ∉ T then p else 0) else 0
          have hA_mem : ∀ Q : Alloc n m, (∃ j, Q.bundle j = Finset.univ) →
              ∃ k, Q i0 = some k ∧ Q i1 = some k := by
            rintro Q ⟨k, hk⟩
            refine ⟨k, ?_, ?_⟩
            · have : i0 ∈ Q.bundle k := by rw [hk]; exact Finset.mem_univ _
              simpa [Alloc.bundle] using this
            · have : i1 ∈ Q.bundle k := by rw [hk]; exact Finset.mem_univ _
              simpa [Alloc.bundle] using this
          have hform : ∀ p γ : ℝ, 0 ≤ p → 0 ≤ γ →
              (γ < 2*p → mbaProfit (fun _ => 0) tb γ (V p) = 2 * max p γ - 2*p) ∧
              (2*p < γ → mbaProfit (fun _ => 0) tb γ (V p) = 0) := by
            intro p γ hp hγ
            let f0 : Alloc n m → ℝ := fun Q => if Q i0 = some b0 ∧ Q i1 ≠ some b0 then p else 0
            let f1 : Alloc n m → ℝ := fun Q => if Q i1 = some b1 ∧ Q i0 ≠ some b1 then p else 0
            have hS : ∀ Q, amaScore (fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (mbaBoost γ) (V p) Q
                = f0 Q + f1 Q + mbaBoost γ Q := by
              intro Q
              unfold amaScore
              rw [Fintype.sum_eq_add b0 b1 hb]
              · simp [V, f0, f1, Alloc.bundle, hb.symm]
              · intro j hj; simp [V, hj.1, hj.2]
            have hf0A : ∀ Q, (∃ j, Q.bundle j = Finset.univ) → f0 Q = 0 := by
              intro Q hQ; obtain ⟨k, h0, h1⟩ := hA_mem Q hQ
              simp only [f0]; rw [if_neg]; rintro ⟨h2, h3⟩; rw [h0] at h2; rw [h1, h2] at h3
              exact h3 rfl
            have hf1A : ∀ Q, (∃ j, Q.bundle j = Finset.univ) → f1 Q = 0 := by
              intro Q hQ; obtain ⟨k, h0, h1⟩ := hA_mem Q hQ
              simp only [f1]; rw [if_neg]; rintro ⟨h2, h3⟩; rw [h1] at h2; rw [h0, h2] at h3
              exact h3 rfl
            have hf0le : ∀ Q, f0 Q ≤ p := by intro Q; simp only [f0]; split_ifs <;> linarith
            have hf1le : ∀ Q, f1 Q ≤ p := by intro Q; simp only [f1]; split_ifs <;> linarith
            have hup : ∀ Q, f0 Q + f1 Q + mbaBoost γ Q ≤ max (2*p) γ := by
              intro Q
              by_cases hQ : ∃ j, Q.bundle j = Finset.univ
              · rw [hf0A Q hQ, hf1A Q hQ, hbA γ Q hQ]; simp
              · rw [hbB γ Q hQ]
                have := hf0le Q; have := hf1le Q
                have := le_max_left (2*p) γ
                linarith
            have hWeq : ∀ j Q, Q.bundle j = ∅ →
                amaScoreWithout (fun _ => (0:ℝ)) j (fun _ => (1:ℝ)) (mbaBoost γ) (V p) Q
                  = f0 Q + f1 Q + mbaBoost γ Q := by
              intro j Q hQ; rw [hsw, hS, hQ]; simp [V]
            let Qb : Alloc n m := fun i => if i = i0 then some b0 else if i = i1 then some b1 else none
            let Q0o : Alloc n m := fun i => if i = i0 then some b0 else none
            let Q1o : Alloc n m := fun i => if i = i1 then some b1 else none
            let Qa0 : Alloc n m := fun _ => some b0
            let Qa1 : Alloc n m := fun _ => some b1
            have nQb : ¬ ∃ j, Qb.bundle j = Finset.univ := by
              intro h; obtain ⟨k, h0, h1⟩ := hA_mem _ h
              simp [Qb, hi.symm] at h0 h1; exact hb (h0.trans h1.symm)
            have nQ0o : ¬ ∃ j, Q0o.bundle j = Finset.univ := by
              intro h; obtain ⟨k, h0, h1⟩ := hA_mem _ h
              simp [Q0o, hi.symm] at h1
            have nQ1o : ¬ ∃ j, Q1o.bundle j = Finset.univ := by
              intro h; obtain ⟨k, h0, h1⟩ := hA_mem _ h
              simp [Q1o, hi] at h0
            have yQa0 : ∃ j, Qa0.bundle j = Finset.univ := ⟨b0, by ext; simp [Alloc.bundle, Qa0]⟩
            have yQa1 : ∃ j, Qa1.bundle j = Finset.univ := ⟨b1, by ext; simp [Alloc.bundle, Qa1]⟩
            have sQb : f0 Qb + f1 Qb + mbaBoost γ Qb = 2 * p := by
              rw [hbB γ _ nQb]; simp [f0, f1, Qb, hi, hi.symm, hb, hb.symm]; ring
            have sQ0o : f0 Q0o + f1 Q0o + mbaBoost γ Q0o = p := by
              rw [hbB γ _ nQ0o]; simp [f0, f1, Q0o, hi, hi.symm, hb, hb.symm]
            have sQ1o : f0 Q1o + f1 Q1o + mbaBoost γ Q1o = p := by
              rw [hbB γ _ nQ1o]; simp [f0, f1, Q1o, hi, hi.symm, hb, hb.symm]
            have sQa0 : f0 Qa0 + f1 Qa0 + mbaBoost γ Qa0 = γ := by
              rw [hbA γ _ yQa0, hf0A _ yQa0, hf1A _ yQa0]; ring
            have sQa1 : f0 Qa1 + f1 Qa1 + mbaBoost γ Qa1 = γ := by
              rw [hbA γ _ yQa1, hf0A _ yQa1, hf1A _ yQa1]; ring
            have eQ1o : Q1o.bundle b0 = ∅ := by
              ext i; simp [Alloc.bundle, Q1o]; intro _; exact hb.symm
            have eQa1 : Qa1.bundle b0 = ∅ := by
              ext i; simp [Alloc.bundle, Qa1, hb.symm]
            have eQ0o : Q0o.bundle b1 = ∅ := by
              ext i; simp [Alloc.bundle, Q0o]; intro _; exact hb
            have eQa0 : Qa0.bundle b1 = ∅ := by
              ext i; simp [Alloc.bundle, Qa0, hb]
            have eQbj : ∀ j, j ≠ b0 → j ≠ b1 → Qb.bundle j = ∅ := by
              intro j h0 h1
              ext i; simp only [Alloc.bundle, Qb, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              split_ifs
              · intro h; exact h0 (Option.some_injective _ h).symm
              · intro h; exact h1 (Option.some_injective _ h).symm
              · simp
            have eQa0j : ∀ j, j ≠ b0 → Qa0.bundle j = ∅ := by
              intro j h0
              have h0' : b0 ≠ j := Ne.symm h0
              ext i; simp [Alloc.bundle, Qa0, h0']
            have hW0 : amaWelfareWithout (fun _ => (0:ℝ)) b0 (fun _ => (1:ℝ)) (mbaBoost γ) (V p)
                = max p γ := by
              unfold amaWelfareWithout
              apply le_antisymm
              · apply Finset.sup'_le
                intro Q hQ
                have hQ' := (Finset.mem_filter.1 hQ).2
                rw [hWeq b0 Q hQ']
                have hz : f0 Q = 0 := by
                  simp only [f0]; rw [if_neg]; rintro ⟨h2, -⟩
                  have : i0 ∈ Q.bundle b0 := by simp [Alloc.bundle, h2]
                  rw [hQ'] at this; simp at this
                rw [hz]
                by_cases hA : ∃ j, Q.bundle j = Finset.univ
                · rw [hf1A Q hA, hbA γ Q hA]; simp
                · rw [hbB γ Q hA]; have := hf1le Q; have := le_max_left p γ; linarith
              · apply max_le
                · have := Finset.le_sup'
                    (amaScoreWithout (fun _ => (0:ℝ)) b0 (fun _ => (1:ℝ)) (mbaBoost γ) (V p))
                    (show Q1o ∈ (Finset.univ.filter fun Q : Alloc n m => Q.bundle b0 = ∅) from Finset.mem_filter.2 ⟨Finset.mem_univ _, eQ1o⟩)
                  rw [hWeq b0 Q1o eQ1o, sQ1o] at this; exact this
                · have := Finset.le_sup'
                    (amaScoreWithout (fun _ => (0:ℝ)) b0 (fun _ => (1:ℝ)) (mbaBoost γ) (V p))
                    (show Qa1 ∈ (Finset.univ.filter fun Q : Alloc n m => Q.bundle b0 = ∅) from Finset.mem_filter.2 ⟨Finset.mem_univ _, eQa1⟩)
                  rw [hWeq b0 Qa1 eQa1, sQa1] at this; exact this
            have hW1 : amaWelfareWithout (fun _ => (0:ℝ)) b1 (fun _ => (1:ℝ)) (mbaBoost γ) (V p)
                = max p γ := by
              unfold amaWelfareWithout
              apply le_antisymm
              · apply Finset.sup'_le
                intro Q hQ
                have hQ' := (Finset.mem_filter.1 hQ).2
                rw [hWeq b1 Q hQ']
                have hz : f1 Q = 0 := by
                  simp only [f1]; rw [if_neg]; rintro ⟨h2, -⟩
                  have : i1 ∈ Q.bundle b1 := by simp [Alloc.bundle, h2]
                  rw [hQ'] at this; simp at this
                rw [hz]
                by_cases hA : ∃ j, Q.bundle j = Finset.univ
                · rw [hf0A Q hA, hbA γ Q hA]; simp
                · rw [hbB γ Q hA]; have := hf0le Q; have := le_max_left p γ; linarith
              · apply max_le
                · have := Finset.le_sup'
                    (amaScoreWithout (fun _ => (0:ℝ)) b1 (fun _ => (1:ℝ)) (mbaBoost γ) (V p))
                    (show Q0o ∈ (Finset.univ.filter fun Q : Alloc n m => Q.bundle b1 = ∅) from Finset.mem_filter.2 ⟨Finset.mem_univ _, eQ0o⟩)
                  rw [hWeq b1 Q0o eQ0o, sQ0o] at this; exact this
                · have := Finset.le_sup'
                    (amaScoreWithout (fun _ => (0:ℝ)) b1 (fun _ => (1:ℝ)) (mbaBoost γ) (V p))
                    (show Qa0 ∈ (Finset.univ.filter fun Q : Alloc n m => Q.bundle b1 = ∅) from Finset.mem_filter.2 ⟨Finset.mem_univ _, eQa0⟩)
                  rw [hWeq b1 Qa0 eQa0, sQa0] at this; exact this
            have hWo : ∀ j, j ≠ b0 → j ≠ b1 →
                amaWelfareWithout (fun _ => (0:ℝ)) j (fun _ => (1:ℝ)) (mbaBoost γ) (V p)
                  = max (2*p) γ := by
              intro j h0 h1
              unfold amaWelfareWithout
              apply le_antisymm
              · apply Finset.sup'_le
                intro Q hQ
                have hQ' := (Finset.mem_filter.1 hQ).2
                rw [hWeq j Q hQ']
                exact hup Q
              · apply max_le
                · have := Finset.le_sup'
                    (amaScoreWithout (fun _ => (0:ℝ)) j (fun _ => (1:ℝ)) (mbaBoost γ) (V p))
                    (show Qb ∈ (Finset.univ.filter fun Q : Alloc n m => Q.bundle j = ∅) from Finset.mem_filter.2 ⟨Finset.mem_univ _, eQbj j h0 h1⟩)
                  rw [hWeq j Qb (eQbj j h0 h1), sQb] at this; exact this
                · have := Finset.le_sup'
                    (amaScoreWithout (fun _ => (0:ℝ)) j (fun _ => (1:ℝ)) (mbaBoost γ) (V p))
                    (show Qa0 ∈ (Finset.univ.filter fun Q : Alloc n m => Q.bundle j = ∅) from Finset.mem_filter.2 ⟨Finset.mem_univ _, eQa0j j h0⟩)
                  rw [hWeq j Qa0 (eQa0j j h0), sQa0] at this; exact this
            have hsumW : ∑ j, amaWelfareWithout (fun _ => (0:ℝ)) j (fun _ => (1:ℝ)) (mbaBoost γ) (V p)
                = 2 * max p γ + ((n:ℝ) - 2) * max (2*p) γ := by
              have : ∑ j, amaWelfareWithout (fun _ => (0:ℝ)) j (fun _ => (1:ℝ)) (mbaBoost γ) (V p)
                  = ∑ j, (amaWelfareWithout (fun _ => (0:ℝ)) j (fun _ => (1:ℝ)) (mbaBoost γ) (V p)
                      - max (2*p) γ) + n * max (2*p) γ := by
                simp [Finset.sum_sub_distrib]
              rw [this, Fintype.sum_eq_add b0 b1 hb (fun j hj => by rw [hWo j hj.1 hj.2]; ring),
                hW0, hW1]
              ring
            have hmQ := hmax (fun _ => (0:ℝ)) tb htb (mbaBoost γ) (V p)
            set Qs := amaAllocation (fun _ => (0:ℝ)) tb (fun _ => (1:ℝ)) (mbaBoost γ) (V p)
            have hM : amaScore (fun _ => (0:ℝ)) (fun _ => (1:ℝ)) (mbaBoost γ) (V p) Qs = max (2*p) γ := by
              apply le_antisymm
              · rw [hS]; exact hup Qs
              · apply max_le
                · have := hmQ Qb; rw [hS Qb, sQb] at this; exact this
                · have := hmQ Qa0; rw [hS Qa0, sQa0] at this; exact this
            constructor
            · intro hlt
              have hmx : max (2*p) γ = 2*p := max_eq_left hlt.le
              have hB : ¬ ∃ j, Qs.bundle j = Finset.univ := by
                intro hA
                have := hM; rw [hS, hf0A Qs hA, hf1A Qs hA, hbA γ Qs hA, hmx] at this
                linarith
              rw [hprof, hsumW, hM, hmx, hbB γ Qs hB]
              ring
            · intro hlt
              have hmx : max (2*p) γ = γ := max_eq_right hlt.le
              have hmx' : max p γ = γ := max_eq_right (by linarith)
              have hA : ∃ j, Qs.bundle j = Finset.univ := by
                by_contra hB
                have := hM; rw [hS, hbB γ Qs hB, hmx] at this
                have := hf0le Qs; have := hf1le Qs
                linarith
              rw [hprof, hsumW, hM, hmx, hmx', hbA γ Qs hA]
              ring
          have hpat : ∀ β0 β1 : Bool, ∃ γ : ℝ, 0 ≤ γ ∧
              (β0 = true ↔ (1:ℝ) < mbaProfit (fun _ => 0) tb γ (V 4)) ∧
              (β1 = true ↔ (1:ℝ) < mbaProfit (fun _ => 0) tb γ (V 6)) := by
            intro β0 β1
            cases β0 <;> cases β1
            · refine ⟨0, le_refl _, ?_, ?_⟩
              · rw [(hform 4 0 (by norm_num) le_rfl).1 (by norm_num)]; norm_num [max_def]
              · rw [(hform 6 0 (by norm_num) le_rfl).1 (by norm_num)]; norm_num [max_def]
            · refine ⟨10, by norm_num, ?_, ?_⟩
              · rw [(hform 4 10 (by norm_num) (by norm_num)).2 (by norm_num)]; norm_num [max_def]
              · rw [(hform 6 10 (by norm_num) (by norm_num)).1 (by norm_num)]; norm_num [max_def]
            · refine ⟨5, by norm_num, ?_, ?_⟩
              · rw [(hform 4 5 (by norm_num) (by norm_num)).1 (by norm_num)]; norm_num [max_def]
              · rw [(hform 6 5 (by norm_num) (by norm_num)).1 (by norm_num)]; norm_num [max_def]
            · refine ⟨7, by norm_num, ?_, ?_⟩
              · rw [(hform 4 7 (by norm_num) (by norm_num)).1 (by norm_num)]; norm_num [max_def]
              · rw [(hform 6 7 (by norm_num) (by norm_num)).1 (by norm_num)]; norm_num [max_def]
          refine ⟨![V 4, V 6], fun _ => 1, ?_⟩
          intro b
          obtain ⟨γ, hγ0, h0, h1⟩ := hpat (b 0) (b 1)
          refine ⟨mbaProfit (fun _ => 0) tb γ, ⟨γ, hγ0, rfl⟩, ?_⟩
          intro i
          fin_cases i
          · simpa using h0
          · simpa using h1
