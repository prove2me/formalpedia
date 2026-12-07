-- Prove2me | solution 1 for RankRobustAssort.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:31:29.121929+00:00
-- url     : https://prove2.me/submissions/dbc5d212-9d5d-4c00-8dc7-367611bc1851

import Mathlib
import Definitions.hex_c6.hex_c4.Def_RankRobustAssort_IsOptimalRO
import Definitions.hex_59.hex_4e.Def_RankRobustAssort_SHat
import Definitions.hex_5f.hex_88.Def_RankRobustAssort_Supplement_revPast

namespace RankRobustAssort.Supplement

/-- **Theorem 2.** Suppose that `ℳ = S̃`, that `η = 0`, and that the revenues `r₁ < ⋯ < r_n` are
fixed. Then for every assortment `S̄ ∈ Ŝ` there exists a realization of the historical data
`v ≡ (v_{m,i} : m ∈ ℳ, i ∈ S_m)` such that `S̄` is the unique optimal solution of `(RO)`.

Sturt, arXiv:2112.05010v4, Theorem 2, p.14; Definition 1, p.14.

Formalization Note: the instance `P` (with `P.S = revPast n`, i.e. `ℳ = S̃`) fixes the revenues
`P.r` and the norm; its own data, radius and norm play no further role, since `Ŝ` depends only on
the revenues and the past assortments. The conclusion produces a new instance `Q` with the same
revenues, the same past assortments, the same norm and `η = 0`, whose data `Q.v` is a valid
realization (the `Problem` fields: `0 ≤ v ≤ 1`, `∑_{i} v_{m,i} = 1`, `v_{m,i} = 0` for `i ∉ S_m`),
whose consistent set `𝒰` is nonempty (the paper's standing assumption, p.8, so that `(RO)` is in the
paper's setting and `worstCase` is a true minimum), for which `S̄` is optimal for `(RO)`, and for
which every optimal assortment of `(RO)` (optimality against all of `𝒮`) equals `S̄`.
`1 ≤ n` is the domain of Definition 1 (`S₁ = {0,n}` needs `n` to be a product). -/
theorem theorem_2_p2o_stage3 {n : ℕ} (hn : 1 ≤ n) (P : Problem n n) (hS : P.S = revPast n)
    (Sbar : Finset (Fin (n + 1))) (hSbar : Sbar ∈ SHat P) :
    ∃ Q : Problem n n, Q.r = P.r ∧ Q.S = P.S ∧ Q.η = 0 ∧ Q.norm = P.norm ∧
      (consistentSet Q).Nonempty ∧ IsOptimalRO Q Sbar ∧
      ∀ S : Finset (Fin (n + 1)), IsOptimalRO Q S → S = Sbar := by
        classical
        have r0 : P.r 0 = 0 := P.r_zero
        have rmono : StrictMono P.r := P.r_strictMono
        have rnn : ∀ i, 0 ≤ P.r i := fun i => by
          rcases (Fin.zero_le i).eq_or_lt with h | h
          · rw [← h, r0]
          · exact r0 ▸ (rmono h).le
        have rle : ∀ i j : Fin (n+1), i.val ≤ j.val → P.r i ≤ P.r j := fun i j h => rmono.monotone h
        have rlt : ∀ i j : Fin (n+1), i.val < j.val → P.r i < P.r j := fun i j h => rmono h
        have hlastv : (Fin.last n).val = n := rfl
        have h0Sbar : (0 : Fin (n+1)) ∈ Sbar := hSbar.1
        have memS : ∀ (k : Fin n) (x : Fin (n+1)), x ∈ P.S k ↔ (x.val ≤ k.val ∨ x = Fin.last n) := by
          intro k x; rw [hS]; simp [revPast]
        have hlast : Fin.last n ∈ Sbar := by
          apply hSbar.2 0 h0Sbar (Fin.last n) (rlt _ _ (by simp; omega))
          intro m _
          simp [Mset, memS]
        have subv : ∀ a b : Fin (n+1), ((a - b : Fin (n+1)) : ℕ) = if b ≤ a then a.val - b.val else n + 1 + a.val - b.val := by
          intro a b
          split_ifs with h
          · exact Fin.coe_sub_iff_le.mpr h
          · exact Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)
        have crv : ∀ p j : Fin (n+1), ((Fin.cycleRange p j : Fin (n+1)) : ℕ) = if j.val < p.val then j.val + 1 else if j = p then 0 else j.val := by
          intro p j
          split_ifs with h1 h2
          · exact Fin.coe_cycleRange_of_lt h1
          · subst h2; simp
          · rw [Fin.cycleRange_of_gt]; exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        have top_exists : ∀ (σ : Equiv.Perm (Fin (n+1))) (S : Finset (Fin (n+1))), S.Nonempty → ∃ i, IsTop σ S i := by
          intro σ S hS
          obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun j => σ j) hS
          exact ⟨i, hi, hmin⟩
        have top_unique : ∀ (σ : Equiv.Perm (Fin (n+1))) (S : Finset (Fin (n+1))) (i j : Fin (n+1)), IsTop σ S i → IsTop σ S j → i = j := by
          intro σ S i j hi hj
          exact σ.injective (le_antisymm (hi.2 j hj.1) (hj.2 i hi.1))
        let R : Finset (Fin (n+1)) → Equiv.Perm (Fin (n+1)) → ℝ := fun S σ => ∑ i, P.r i * (if IsTop σ S i then 1 else 0)
        have R_eq : ∀ (S : Finset (Fin (n+1))) (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)), IsTop σ S i → R S σ = P.r i := by
          intro S σ i hi
          simp only [R]
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hj; rw [if_neg (fun h => hj (top_unique σ S j i h hi))]; simp
          · simp
        have R_nn : ∀ (S : Finset (Fin (n+1))) (σ : Equiv.Perm (Fin (n+1))), 0 ≤ R S σ := fun S σ => Finset.sum_nonneg (fun i _ => by
          have := rnn i; split_ifs <;> simp [this])
        have R_le : ∀ (S : Finset (Fin (n+1))) (σ : Equiv.Perm (Fin (n+1))), R S σ ≤ P.r (Fin.last n) := by
          intro S σ
          rcases S.eq_empty_or_nonempty with h | h
          · subst h; simp [R, IsTop]; exact rnn _
          · obtain ⟨i, hi⟩ := top_exists σ S h
            rw [R_eq S σ i hi]; exact rle _ _ (by simp; omega)
        have rev_eq : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))), revenue P.r lam S = ∑ σ, lam σ * R S σ := by
          intro lam S
          simp only [revenue, choiceProb, R, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun i _ => ?_))
          split_ifs <;> ring
        have cp_eq : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))) (i : Fin (n+1)), choiceProb lam S i = ∑ σ, lam σ * (if IsTop σ S i then 1 else 0) := by
          intro lam S i
          simp [choiceProb, mul_ite]
        have cp_nn : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))) (i : Fin (n+1)), IsDist lam → 0 ≤ choiceProb lam S i := fun lam S i hd =>
          Finset.sum_nonneg (fun σ _ => by split_ifs; exact hd.1 σ; exact le_refl _)
        have cp_le : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))) (i : Fin (n+1)), IsDist lam → choiceProb lam S i ≤ 1 := by
          intro lam S i hd
          rw [← hd.2]
          exact Finset.sum_le_sum (fun σ _ => by split_ifs; exact le_refl _; exact hd.1 σ)
        have cp_sum : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))), IsDist lam → S.Nonempty → ∑ i, choiceProb lam S i = 1 := by
          intro lam S hd hne
          rw [← hd.2]
          simp only [choiceProb]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          obtain ⟨i, hi⟩ := top_exists σ S hne
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hj; rw [if_neg (fun h => hj (top_unique σ S j i h hi))]
          · simp
        have cp_off : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))) (i : Fin (n+1)), i ∉ S → choiceProb lam S i = 0 := by
          intro lam S i hi
          simp [choiceProb, IsTop, hi]
        have hn0 : (0 : Fin (n+1)) ≠ Fin.last n := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        let r1 : ℝ := P.r ⟨1, by omega⟩
        have r1pos : 0 < r1 := by rw [← r0]; exact rlt _ _ (by simp)
        have rlastpos : 0 < P.r (Fin.last n) := lt_of_lt_of_le r1pos (rle _ _ (by simp; omega))
        have r1le : ∀ p : Fin (n+1), p ≠ 0 → r1 ≤ P.r p := by
          intro p hp
          apply rle; have : p.val ≠ 0 := fun h => hp (Fin.ext h)
          simp; omega
        let ρ : Fin (n+1) → Equiv.Perm (Fin (n+1)) := fun p => if p ∈ Sbar then Fin.cycleRange p else Equiv.subRight p
        let ε : ℝ := r1 / (2 * ((n:ℝ)+1) * P.r (Fin.last n))
        have εpos : 0 < ε := by positivity
        let u : Fin (n+1) → ℝ := fun p => if p ∈ Sbar then 1 else ε
        have u_pos : ∀ p, 0 < u p := fun p => by
          simp only [u]; split_ifs
          · norm_num
          · exact εpos
        let T : Finset (Fin (n+1)) := Finset.univ.erase 0
        let K : ℝ := ∑ p ∈ T, u p
        have hlastT : Fin.last n ∈ T := by simp [T]; omega
        have Kpos : 0 < K := Finset.sum_pos (fun p _ => u_pos p) ⟨_, hlastT⟩
        let lamS : Equiv.Perm (Fin (n+1)) → ℝ := fun σ => (∑ p ∈ T, u p * (if σ = ρ p then 1 else 0)) / K
        have lam_sum : ∀ F : Equiv.Perm (Fin (n+1)) → ℝ, ∑ σ, lamS σ * F σ = (∑ p ∈ T, u p * F (ρ p)) / K := by
          intro F
          simp only [lamS, Finset.sum_div, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.sum_eq_single (ρ p)]
          · simp; ring
          · intro b _ hb; simp [hb]
          · simp
        have lamD : IsDist lamS := by
          refine ⟨fun σ => div_nonneg (Finset.sum_nonneg (fun p _ => mul_nonneg (u_pos p).le (by split_ifs <;> norm_num))) Kpos.le, ?_⟩
          have := lam_sum (fun _ => 1)
          simp only [mul_one] at this
          rw [this]; exact div_self Kpos.ne'
        have hSne : ∀ k, (P.S k).Nonempty := fun k => ⟨0, (memS k 0).2 (Or.inl (by simp))⟩
        let Q : Problem n n :=
          { r := P.r, r_zero := P.r_zero, r_strictMono := P.r_strictMono, S := P.S,
            v := fun k i => choiceProb lamS (P.S k) i,
            v_nonneg := fun k i => cp_nn lamS _ i lamD,
            v_le_one := fun k i => cp_le lamS _ i lamD,
            v_sum := fun k => cp_sum lamS _ lamD (hSne k),
            v_off := fun k i hi => cp_off lamS _ i hi,
            η := 0, η_nonneg := le_refl _, norm := P.norm }
        have lamU : lamS ∈ consistentSet Q := by
          refine ⟨lamD, fun _ _ => 0, ?_, fun m i _ => by simp [Q]⟩
          show errNorm P.norm P.S (fun _ _ => 0) ≤ 0
          cases P.norm
          · simp [errNorm]
          · simp only [errNorm, nnnorm_zero]
            refine le_of_eq ?_
            norm_cast
            exact le_antisymm (Finset.sup_le fun m _ => Finset.sup_le fun i _ => le_rfl) zero_le
        have Ucons : ∀ lam ∈ consistentSet Q, IsDist lam ∧ ∀ k i, choiceProb lam (P.S k) i = choiceProb lamS (P.S k) i := by
          rintro lam ⟨hd, e, he, heq⟩
          refine ⟨hd, fun k i => ?_⟩
          by_cases hi : i ∈ P.S k
          · have h1 := heq k i hi
            change choiceProb lam (P.S k) i - choiceProb lamS (P.S k) i = e k i at h1
            have : e k i = 0 := by
              change errNorm P.norm P.S e ≤ 0 at he
              cases hc : P.norm
              · rw [hc] at he; simp only [errNorm] at he
                have h2 : ∑ m, ∑ i ∈ P.S m, |e m i| = 0 := le_antisymm he (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
                rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at h2
                have h3 := h2 k (Finset.mem_univ _)
                rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)] at h3
                exact abs_eq_zero.mp (h3 i hi)
              · rw [hc] at he; simp only [errNorm] at he
                have h4 : ‖e k i‖₊ ≤ (Finset.univ.sup fun m => (P.S m).sup fun i => ‖e m i‖₊) :=
                  le_trans (Finset.le_sup (f := fun i => ‖e k i‖₊) hi) (Finset.le_sup (f := fun m => (P.S m).sup fun i => ‖e m i‖₊) (Finset.mem_univ k))
                have h5 : ((Finset.univ.sup fun m => (P.S m).sup fun i => ‖e m i‖₊ : NNReal) : ℝ) = 0 := le_antisymm he (NNReal.coe_nonneg _)
                have h6 : ‖e k i‖₊ = 0 := by
                  have h7 := NNReal.coe_eq_zero.mp h5
                  rw [h7] at h4
                  exact le_antisymm h4 zero_le
                simpa using h6
            linarith
          · rw [cp_off _ _ _ hi, cp_off _ _ _ hi]
        have rev_nn : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) (S : Finset (Fin (n+1))), IsDist lam → 0 ≤ revenue P.r lam S :=
          fun lam S hd => Finset.sum_nonneg (fun i _ => mul_nonneg (rnn i) (cp_nn lam S i hd))
        have worst_le : ∀ S, worstCase Q S ≤ revenue P.r lamS S := by
          intro S
          apply csInf_le
          · refine ⟨0, ?_⟩
            rintro _ ⟨lam, hlam, rfl⟩
            exact rev_nn lam S (Ucons lam hlam).1
          · exact ⟨lamS, lamU, rfl⟩
        have le_worst : ∀ S (W : ℝ), (∀ lam ∈ consistentSet Q, W ≤ revenue P.r lam S) → W ≤ worstCase Q S := by
          intro S W h
          apply le_csInf (Set.Nonempty.image _ ⟨lamS, lamU⟩)
          rintro _ ⟨lam, hlam, rfl⟩
          exact h lam hlam
        have F1 : ∀ p ∈ Sbar, p ≠ 0 → ∀ S : Finset (Fin (n+1)), 0 ∈ S → (p ∈ S → R S (ρ p) = P.r p) ∧ (p ∉ S → R S (ρ p) = 0) := by
          intro p hp hp0 S h0
          have hρ : ρ p = Fin.cycleRange p := by simp [ρ, hp]
          have hpv : p.val ≠ 0 := fun h => hp0 (Fin.ext h)
          rw [hρ]
          constructor
          · intro hpS
            exact R_eq _ _ _ ⟨hpS, fun j _ => by simp⟩
          · intro hpS
            rw [R_eq _ _ 0 ⟨h0, fun j hj => ?_⟩, r0]
            have hjp : j ≠ p := fun h => hpS (h ▸ hj)
            have hj1 : (Fin.cycleRange p j : Fin (n+1)) ≠ 0 := by
              intro h; apply hjp; apply (Fin.cycleRange p).injective; rw [h, Fin.cycleRange_self]
            have h01 : ((Fin.cycleRange p 0 : Fin (n+1)) : ℕ) = 1 := by
              rw [crv, if_pos (show (0:Fin (n+1)).val < p.val by rw [Fin.val_zero]; omega)]; simp
            rw [Fin.le_iff_val_le_val, h01]
            have : ((Fin.cycleRange p j : Fin (n+1)) : ℕ) ≠ 0 := fun h => hj1 (Fin.ext h)
            omega
        have subTop : ∀ (p : Fin (n+1)) (S : Finset (Fin (n+1))) (y x : Fin (n+1)), IsTop (Equiv.subRight p) S y → x ∈ S → p.val ≤ x.val → p.val ≤ y.val ∧ y.val ≤ x.val := by
          intro p S y x hy hx hpx
          have h := hy.2 x hx
          simp only [Equiv.subRight_apply] at h
          rw [Fin.le_iff_val_le_val, subv, subv] at h
          have hxl := x.isLt; have hyl := y.isLt
          have hpx' : p ≤ x := Fin.le_iff_val_le_val.mpr hpx
          rw [if_pos hpx'] at h
          by_cases hpy : p ≤ y
          · rw [if_pos hpy] at h; rw [Fin.le_iff_val_le_val] at hpy; omega
          · rw [if_neg hpy] at h; omega
        have subTopSelf : ∀ (c : Fin (n+1)) (S : Finset (Fin (n+1))), c ∈ S → IsTop (Equiv.subRight c) S c :=
          fun c S hc => ⟨hc, fun j _ => by simp [Equiv.subRight_apply]⟩
        have Phi : ∀ S, revenue P.r lamS S = (∑ p ∈ T, u p * R S (ρ p)) / K := fun S => by rw [rev_eq, lam_sum]
        have key2 : ∀ S, 0 ∈ S → S ≠ Sbar → revenue P.r lamS S < revenue P.r lamS Sbar := by
          intro S h0 hne
          rw [Phi, Phi]
          apply div_lt_div_of_pos_right _ Kpos
          by_cases hsub : Sbar ⊆ S
          · obtain ⟨c, hcS, hcSbar⟩ : ∃ c ∈ S, c ∉ Sbar := by
              by_contra h; push Not at h; exact hne (Finset.Subset.antisymm h hsub)
            have hc0 : c ≠ 0 := fun h => hcSbar (h ▸ h0Sbar)
            apply Finset.sum_lt_sum
            · intro p hp
              apply mul_le_mul_of_nonneg_left _ (u_pos p).le
              by_cases hpS : p ∈ Sbar
              · have hp0 : p ≠ 0 := (Finset.mem_erase.mp hp).1
                rw [(F1 p hpS hp0 S h0).1 (hsub hpS), (F1 p hpS hp0 Sbar h0Sbar).1 hpS]
              · have hρ : ρ p = Equiv.subRight p := by simp [ρ, hpS]
                rw [hρ]
                obtain ⟨y, hy⟩ := top_exists (Equiv.subRight p) Sbar ⟨0, h0Sbar⟩
                obtain ⟨y', hy'⟩ := top_exists (Equiv.subRight p) S ⟨0, h0⟩
                have h1 := (subTop p Sbar y (Fin.last n) hy hlast (by simp; omega)).1
                have h2 := (subTop p S y' y hy' (hsub hy.1) h1).2
                rw [R_eq _ _ _ hy, R_eq _ _ _ hy']
                exact rle _ _ h2
            · refine ⟨c, by simp [T, hc0], ?_⟩
              apply mul_lt_mul_of_pos_left _ (u_pos c)
              have hρ : ρ c = Equiv.subRight c := by simp [ρ, hcSbar]
              rw [hρ]
              obtain ⟨y, hy⟩ := top_exists (Equiv.subRight c) Sbar ⟨0, h0Sbar⟩
              have h1 := (subTop c Sbar y (Fin.last n) hy hlast (by simp; omega)).1
              have hyc : y ≠ c := fun h => hcSbar (h ▸ hy.1)
              rw [R_eq _ _ _ hy, R_eq _ _ _ (subTopSelf c S hcS)]
              apply rlt; have : y.val ≠ c.val := fun h => hyc (Fin.ext h)
              omega
          · obtain ⟨p, hpSbar, hpS⟩ : ∃ p ∈ Sbar, p ∉ S := by
              by_contra h; push Not at h; exact hsub h
            have hp0 : p ≠ 0 := fun h => hpS (h ▸ h0)
            have hεr : 0 ≤ ε * P.r (Fin.last n) := by positivity
            have hterm : ∀ q ∈ T, u q * R S (ρ q) ≤ u q * R Sbar (ρ q) + ε * P.r (Fin.last n) - (if q = p then P.r p else 0) := by
              intro q hq
              have hq0 : q ≠ 0 := (Finset.mem_erase.mp hq).1
              by_cases hqS : q ∈ Sbar
              · have uq : u q = 1 := by simp [u, hqS]
                rw [uq, (F1 q hqS hq0 Sbar h0Sbar).1 hqS]
                by_cases hqp : q = p
                · subst hqp; rw [(F1 q hqS hq0 S h0).2 hpS]; simp; linarith
                · rw [if_neg hqp]
                  by_cases hqS' : q ∈ S
                  · rw [(F1 q hqS hq0 S h0).1 hqS']; linarith
                  · rw [(F1 q hqS hq0 S h0).2 hqS']; linarith [rnn q]
              · have uq : u q = ε := by simp [u, hqS]
                have hqp : q ≠ p := fun h => hqS (h ▸ hpSbar)
                rw [uq, if_neg hqp]
                have := R_le S (ρ q); have := R_nn Sbar (ρ q)
                nlinarith
            have hcard : T.card = n := by simp [T]
            calc ∑ q ∈ T, u q * R S (ρ q) ≤ ∑ q ∈ T, (u q * R Sbar (ρ q) + ε * P.r (Fin.last n) - (if q = p then P.r p else 0)) := Finset.sum_le_sum hterm
              _ = ∑ q ∈ T, u q * R Sbar (ρ q) + n * (ε * P.r (Fin.last n)) - P.r p := by
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard, Finset.sum_ite_eq']
                simp [T, hp0]
              _ < _ := by
                have e1 : ε * P.r (Fin.last n) = r1 / (2*((n:ℝ)+1)) := by simp only [ε]; field_simp
                have := r1le p hp0
                have : (n:ℝ) * (r1 / (2*((n:ℝ)+1))) < r1 := by
                  rw [show (n:ℝ) * (r1 / (2*((n:ℝ)+1))) = r1 * n / (2*((n:ℝ)+1)) by ring, div_lt_iff₀ (by positivity)]
                  nlinarith
                rw [e1]; linarith
        have crTopP : ∀ (p : Fin (n+1)) (S : Finset (Fin (n+1))), p ∈ S → IsTop (Fin.cycleRange p) S p :=
          fun p S hp => ⟨hp, fun j _ => by simp⟩
        have crTop0 : ∀ (p : Fin (n+1)), p ≠ 0 → ∀ S : Finset (Fin (n+1)), 0 ∈ S → p ∉ S → IsTop (Fin.cycleRange p) S 0 := by
          intro p hp0 S h0 hpS
          have hpv : p.val ≠ 0 := fun h => hp0 (Fin.ext h)
          refine ⟨h0, fun j hj => ?_⟩
          have hjp : j ≠ p := fun h => hpS (h ▸ hj)
          have hj1 : (Fin.cycleRange p j : Fin (n+1)) ≠ 0 := by
            intro h; apply hjp; apply (Fin.cycleRange p).injective; rw [h, Fin.cycleRange_self]
          have h01 : ((Fin.cycleRange p 0 : Fin (n+1)) : ℕ) = 1 := by
            rw [crv, if_pos (show (0:Fin (n+1)).val < p.val by rw [Fin.val_zero]; omega)]; simp
          rw [Fin.le_iff_val_le_val, h01]
          have : ((Fin.cycleRange p j : Fin (n+1)) : ℕ) ≠ 0 := fun h => hj1 (Fin.ext h)
          omega
        let pk : Fin n → Fin n := fun k => ⟨k.val - 1, by omega⟩
        let kl : Fin n := ⟨n - 1, by omega⟩
        let tt : Fin n → Fin (n+1) := fun k => if Fin.castSucc k ∈ Sbar then 0 else Fin.last n
        let cc : Fin n → ℝ := fun k => if Fin.castSucc k ∈ Sbar then P.r (Fin.castSucc k) else R Sbar (ρ (Fin.castSucc k))
        let I : Fin n → Fin (n+1) → Equiv.Perm (Fin (n+1)) → ℝ := fun k t σ => if IsTop σ (P.S k) t then 1 else 0
        let g : Equiv.Perm (Fin (n+1)) → ℝ := fun σ => P.r (Fin.last n) * I kl (Fin.last n) σ + ∑ k, cc k * (I (pk k) (tt k) σ - I k (tt k) σ)
        have cpI : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ) k t, ∑ σ, lam σ * I k t σ = choiceProb lam (P.S k) t :=
          fun lam k t => (cp_eq lam _ t).symm
        have Gid : ∀ (lam : Equiv.Perm (Fin (n+1)) → ℝ), ∑ σ, lam σ * g σ = P.r (Fin.last n) * choiceProb lam (P.S kl) (Fin.last n) + ∑ k, cc k * (choiceProb lam (P.S (pk k)) (tt k) - choiceProb lam (P.S k) (tt k)) := by
          intro lam
          have h : ∀ σ, lam σ * g σ = P.r (Fin.last n) * (lam σ * I kl (Fin.last n) σ) + ∑ k, cc k * (lam σ * I (pk k) (tt k) σ - lam σ * I k (tt k) σ) := by
            intro σ; simp only [g, mul_add, Finset.mul_sum]
            congr 1
            · ring
            · exact Finset.sum_congr rfl (fun k _ => by ring)
          rw [Finset.sum_congr rfl (fun σ _ => h σ), Finset.sum_add_distrib, ← Finset.mul_sum, cpI, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, cpI, cpI]
        have memKl : ∀ j, j ∈ P.S kl := by
          intro j; rw [memS]
          by_cases h : j.val ≤ n - 1
          · left; exact h
          · right; ext; simp; have := j.isLt; omega
        have tt_mem : ∀ k k', tt k ∈ P.S k' := by
          intro k k'; rw [memS]; simp only [tt]; split_ifs
          · left; simp
          · right; rfl
        let Ev : Fin n → Equiv.Perm (Fin (n+1)) → Prop := fun k σ => IsTop σ (P.S (pk k)) (tt k) ∧ ¬ IsTop σ (P.S k) (tt k)
        have hD : ∀ k σ, I (pk k) (tt k) σ - I k (tt k) σ = if Ev k σ then 1 else 0 := by
          intro k σ
          simp only [I, Ev]
          by_cases h1 : IsTop σ (P.S (pk k)) (tt k) <;> by_cases h2 : IsTop σ (P.S k) (tt k) <;> simp [h1, h2]
          apply h1
          refine ⟨tt_mem k _, fun j hj => h2.2 j ?_⟩
          rw [memS] at hj ⊢; simp only [pk] at hj; omega
        have hgform : ∀ σ, g σ = P.r (Fin.last n) * I kl (Fin.last n) σ + ∑ k, cc k * (if Ev k σ then 1 else 0) := by
          intro σ; simp only [g, hD]
        have ev_lt : ∀ k σ, Ev k σ → 1 ≤ k.val ∧ σ (Fin.castSucc k) < σ (tt k) := by
          intro k σ ⟨h1, h2⟩
          have : ∃ j ∈ P.S k, σ j < σ (tt k) := by
            by_contra hc; push Not at hc; exact h2 ⟨tt_mem k k, hc⟩
          obtain ⟨j, hj, hjlt⟩ := this
          have hj' : j ∉ P.S (pk k) := fun h => absurd (h1.2 j h) (not_le.mpr hjlt)
          rw [memS] at hj hj'; simp only [pk] at hj'
          push Not at hj'
          have hjk : j.val = k.val := by omega
          have hjc : j = Fin.castSucc k := Fin.ext (by simp [hjk])
          refine ⟨by omega, hjc ▸ hjlt⟩
        have excl_lt : ∀ k1 k2 σ, k1.val < k2.val → Ev k1 σ → Ev k2 σ → False := by
          intro k1 k2 σ hlt e1 e2
          have a1 := (ev_lt k1 σ e1).2
          have a2 := e2.1.2 (Fin.castSucc k1) (by rw [memS]; left; simp [pk]; omega)
          have a3 := e1.1.2 (tt k2) (tt_mem k2 _)
          exact absurd (lt_of_lt_of_le a1 (le_trans a3 a2)) (lt_irrefl _)
        have excl : ∀ k1 k2 σ, Ev k1 σ → Ev k2 σ → k1 = k2 := by
          intro k1 k2 σ e1 e2
          rcases lt_trichotomy k1.val k2.val with h | h | h
          · exact (excl_lt k1 k2 σ h e1 e2).elim
          · exact Fin.ext h
          · exact (excl_lt k2 k1 σ h e2 e1).elim
        have exclN : ∀ σ k, IsTop σ (P.S kl) (Fin.last n) → Ev k σ → False := by
          intro σ k hN e
          have a1 := (ev_lt k σ e).2
          have a2 := hN.2 (Fin.castSucc k) (memKl _)
          have a3 := e.1.2 (Fin.last n) (by rw [memS]; right; rfl)
          exact absurd (lt_of_lt_of_le a1 (le_trans a3 a2)) (lt_irrefl _)
        have ev_val : ∀ σ k x, Ev k σ → IsTop σ Sbar x → cc k ≤ P.r x := by
          intro σ k x e hx
          obtain ⟨hk1, hlt⟩ := ev_lt k σ e
          have hxk : k.val ≤ x.val := by
            by_cases hxS : x ∈ P.S (pk k)
            · have b1 := e.1.2 x hxS
              by_cases hk : Fin.castSucc k ∈ Sbar
              · have b2 := hx.2 _ hk
                exact absurd (lt_of_le_of_lt b2 hlt) (not_lt.mpr b1)
              · have htt : tt k = Fin.last n := by simp [tt, hk]
                rw [htt] at b1
                have b2 := hx.2 _ hlast
                have : x = Fin.last n := σ.injective (le_antisymm b2 b1)
                rw [this]; simp
            · rw [memS] at hxS; simp only [pk] at hxS; push Not at hxS; omega
          by_cases hk : Fin.castSucc k ∈ Sbar
          · simp only [cc, if_pos hk]; exact rle _ _ (by simpa using hxk)
          · simp only [cc, if_neg hk]
            have hρ : ρ (Fin.castSucc k) = Equiv.subRight (Fin.castSucc k) := by simp [ρ, hk]
            rw [hρ]
            obtain ⟨y, hy⟩ := top_exists (Equiv.subRight (Fin.castSucc k)) Sbar ⟨0, h0Sbar⟩
            rw [R_eq _ _ _ hy]
            exact rle _ _ (subTop _ Sbar y x hy hx.1 (by simpa using hxk)).2
        have g_le : ∀ σ, g σ ≤ R Sbar σ := by
          intro σ
          obtain ⟨x, hx⟩ := top_exists σ Sbar ⟨0, h0Sbar⟩
          rw [R_eq _ _ _ hx, hgform]
          by_cases hN : IsTop σ (P.S kl) (Fin.last n)
          · have hz : ∀ k, ¬ Ev k σ := fun k h => exclN σ k hN h
            have hxl : x = Fin.last n := top_unique σ Sbar x _ hx ⟨hlast, fun j _ => hN.2 j (memKl j)⟩
            simp [I, hN, hz, hxl]
          · by_cases hex : ∃ k, Ev k σ
            · obtain ⟨k0, hk0⟩ := hex
              rw [Finset.sum_eq_single k0 (fun k _ hk => by rw [if_neg (fun h => hk (excl k k0 σ h hk0))]; simp) (by simp)]
              simp only [I, if_neg hN, if_pos hk0]
              simp only [mul_zero, mul_one, zero_add]
              exact ev_val σ k0 x hk0 hx
            · push Not at hex
              simp [I, hN, hex]; exact rnn x
        have cc_nn : ∀ k, 0 ≤ cc k := by
          intro k; simp only [cc]; split_ifs
          · exact rnn _
          · exact R_nn _ _
        have g_ge : ∀ p ∈ T, R Sbar (ρ p) ≤ g (ρ p) := by
          intro p hp
          have hp0 : p ≠ 0 := (Finset.mem_erase.mp hp).1
          have hpv : p.val ≠ 0 := fun h => hp0 (Fin.ext h)
          rw [hgform (ρ p)]
          have hnn : ∀ k, 0 ≤ cc k * (if Ev k (ρ p) then 1 else 0) := fun k =>
            mul_nonneg (cc_nn k) (by split_ifs <;> norm_num)
          have hI : 0 ≤ P.r (Fin.last n) * I kl (Fin.last n) (ρ p) :=
            mul_nonneg (rnn _) (by simp only [I]; split_ifs <;> norm_num)
          have hsum := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => hnn k)
          by_cases hpl : p = Fin.last n
          · subst hpl
            have hρ : ρ (Fin.last n) = Fin.cycleRange (Fin.last n) := by simp [ρ, hlast]
            rw [hρ] at hsum ⊢
            rw [R_eq _ _ _ (crTopP _ _ hlast)]
            have : I kl (Fin.last n) (Fin.cycleRange (Fin.last n)) = 1 := by
              simp only [I]; rw [if_pos ⟨memKl _, fun j _ => by simp⟩]
            rw [this]; linarith
          · have hpn : p.val < n := by have := p.isLt; have : p.val ≠ n := fun h => hpl (Fin.ext h); omega
            let k : Fin n := ⟨p.val, hpn⟩
            have hck : Fin.castSucc k = p := Fin.ext rfl
            have hRc : R Sbar (ρ p) = cc k := by
              simp only [cc, hck]; split_ifs with h
              · exact (F1 p h hp0 Sbar h0Sbar).1 h
              · rfl
            have hev : Ev k (ρ p) := by
              simp only [Ev, tt, hck]
              by_cases hpS : p ∈ Sbar
              · have hρ : ρ p = Fin.cycleRange p := by simp [ρ, hpS]
                rw [if_pos hpS, hρ]
                constructor
                · apply crTop0 p hp0 _ ((memS _ 0).2 (Or.inl (by simp)))
                  rw [memS]; simp only [pk, k]; push Not; exact ⟨by omega, hpl⟩
                · intro h
                  exact hp0 (top_unique _ _ _ _ (crTopP p (P.S k) ((memS _ _).2 (Or.inl le_rfl))) h)
              · have hρ : ρ p = Equiv.subRight p := by simp [ρ, hpS]
                rw [if_neg hpS, hρ]
                constructor
                · refine ⟨(memS _ _).2 (Or.inr rfl), fun j hj => ?_⟩
                  simp only [Equiv.subRight_apply]
                  rw [Fin.le_iff_val_le_val, subv, subv, if_pos (Fin.le_last p)]
                  rw [memS] at hj; simp only [pk, k] at hj
                  rcases hj with hj | hj
                  · have : ¬ p ≤ j := by rw [Fin.le_iff_val_le_val]; omega
                    rw [if_neg this]; simp; omega
                  · subst hj; simp [Fin.le_last]
                · intro h
                  exact hpl (top_unique _ _ _ _ (subTopSelf p (P.S k) ((memS _ _).2 (Or.inl le_rfl))) h)
            calc R Sbar (ρ p) = cc k * (if Ev k (ρ p) then 1 else 0) := by rw [if_pos hev, mul_one, hRc]
              _ ≤ ∑ k, cc k * (if Ev k (ρ p) then 1 else 0) := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ k)
              _ ≤ _ := by linarith
        have key1 : revenue P.r lamS Sbar ≤ worstCase Q Sbar := by
          have hG : ∀ lam ∈ consistentSet Q, ∑ σ, lam σ * g σ = ∑ σ, lamS σ * g σ := by
            intro lam hlam
            rw [Gid, Gid]
            simp only [(Ucons lam hlam).2]
          have h1 : revenue P.r lamS Sbar ≤ ∑ σ, lamS σ * g σ := by
            rw [rev_eq, lam_sum, lam_sum]
            apply div_le_div_of_nonneg_right _ Kpos.le
            exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (g_ge p hp) (u_pos p).le)
          apply le_worst
          intro lam hlam
          refine le_trans h1 ?_
          rw [← hG lam hlam, rev_eq]
          exact Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (g_le σ) ((Ucons lam hlam).1.1 σ))
        refine ⟨Q, rfl, rfl, rfl, rfl, ⟨lamS, lamU⟩, ⟨h0Sbar, fun S' h0 => ?_⟩, fun S hS' => ?_⟩
        · rcases eq_or_ne S' Sbar with h | h
          · rw [h]
          · exact le_trans (worst_le S') (le_trans (key2 S' h0 h).le key1)
        · by_contra hne
          have := hS'.2 Sbar h0Sbar
          have := worst_le S
          have := key2 S hS'.1 hne
          linarith

end RankRobustAssort.Supplement

theorem solution : type_of% @RankRobustAssort.Supplement.theorem_2_p2o_stage3 := @RankRobustAssort.Supplement.theorem_2_p2o_stage3
