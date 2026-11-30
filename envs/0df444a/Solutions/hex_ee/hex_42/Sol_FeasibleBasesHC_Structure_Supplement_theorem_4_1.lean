-- Prove2me | solution 1 for FeasibleBasesHC.Structure.Supplement.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:49:33.702798+00:00
-- url     : https://prove2.me/submissions/695fe7a7-b3ed-44f8-9ee2-68ee58eb4936

import Mathlib
import Definitions.hex_ff.hex_89.Def_FeasibleBasesHC_Structure_Supplement_Counts

open FeasibleBasesHC
open FeasibleBasesHC.Structure
open FeasibleBasesHC.Structure.Supplement
set_option maxHeartbeats 0

theorem solution {n : ℕ} [NeZero n] (hn : 5 ≤ n) (q : Quadruple n) :
    q.Feasible ↔
      (q.U.card = (n - 2) / 2 ∧ q.L.card = (n - 1) / 2) ∧
      q.pi q.s ∈ q.U ∧
      ∀ i ∈ active q, 0 ≤ alphaS n + ∑ j ∈ I q i, alpha1 q j := by
        (
        constructor
        · intro hfeas
          classical
          obtain ⟨G, hsub, hult⟩ := hfeas
          have hpairpos : ∀ (k : ℕ) (b : ℝ), 2 ≤ k → 0 < b → b < 1 →
              0 < (k:ℝ) * b + k * b ^ (2*k) - ∑ i ∈ Finset.range (2*k), b ^ (i+1) := by
            intro k b hk2 hb0 hb1
            have hpair : ∑ i ∈ Finset.range (2*k), b ^ (i+1) = ∑ i ∈ Finset.range k, (b^(i+1) + b^(2*k-i)) := by
              rw [two_mul, Finset.sum_range_add, Finset.sum_add_distrib]
              congr 1
              rw [← Finset.sum_range_reflect]
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mem_range] at hi
              congr 1; omega
            have hD : (k:ℝ) * b + k * b ^ (2*k) - ∑ i ∈ Finset.range (2*k), b ^ (i+1)
                = ∑ i ∈ Finset.range k, (1 - b^i) * (b - b^(2*k-i)) := by
              rw [hpair]
              have : ∀ i ∈ Finset.range k, (1 - b^i) * (b - b^(2*k-i)) = (b + b^(2*k)) - (b^(i+1) + b^(2*k-i)) := by
                intro i hi
                rw [Finset.mem_range] at hi
                have : b^i * b^(2*k-i) = b^(2*k) := by rw [← pow_add]; congr 1; omega
                rw [pow_succ]; linear_combination this
              rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              simp
            rw [hD]
            have hterm0 : ∀ i ∈ Finset.range k, 0 ≤ (1 - b^i) * (b - b^(2*k-i)) := by
              intro i hi
              rw [Finset.mem_range] at hi
              apply mul_nonneg
              · linarith [pow_le_one₀ hb0.le hb1.le (n := i)]
              · have : b^(2*k-i) ≤ b^1 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
                linarith [pow_one b]
            apply lt_of_lt_of_le _ (Finset.single_le_sum hterm0 (Finset.mem_range.2 (by omega : 1 < k)))
            apply mul_pos
            · simp; linarith
            · have : b^(2*k-1) ≤ b^2 := pow_le_pow_of_le_one hb0.le hb1.le (by omega)
              nlinarith
          have hv1 : ∀ w : Fin n, (w + 1).val = if w.val + 1 < n then w.val + 1 else 0 := by
            intro w
            rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : w.val + 1 = n := by have := w.isLt; omega
              rw [this, Nat.mod_self]
          have hz : ∀ w : Fin n, w = 0 ↔ w.val = 0 := fun w => by rw [Fin.ext_iff]; simp
          have hact0 : ∀ j, j ∈ active q ↔ j ≠ q.s ∧ j ≠ q.s - 1 := by
            intro j; simp [active]
          have hrank_act : ∀ t, t ∈ active q ↔ rank q t < n - 2 := by
            intro t
            have e1 : t = q.s ↔ ((t - (q.s + 1)) + 1).val = 0 := by
              rw [← hz, show t - (q.s + 1) + 1 = t - q.s by abel, sub_eq_zero]
            have e2 : t = q.s - 1 ↔ ((t - (q.s + 1)) + 1 + 1).val = 0 := by
              rw [← hz, show t - (q.s + 1) + 1 + 1 = t - (q.s - 1) by abel, sub_eq_zero]
            have hw1 := hv1 (t - (q.s + 1))
            have hw2 := hv1 (t - (q.s + 1) + 1)
            have := (t - (q.s+1)).isLt
            rw [hact0, ne_eq, ne_eq, e1, e2]
            unfold rank
            split_ifs at hw1 hw2 <;> omega
          have hrank_k : ∀ k : ℕ, k < n → rank q (q.s + 1 + (Fin.ofNat n k)) = k := by
            intro k hk
            unfold rank
            rw [add_sub_cancel_left, Fin.val_ofNat, Nat.mod_eq_of_lt hk]
          have hofv : ∀ j : Fin n, Fin.ofNat n (rank q j) = j - (q.s + 1) := by
            intro j; apply Fin.ext; rw [Fin.val_ofNat]; unfold rank; exact Nat.mod_eq_of_lt (Fin.isLt _)
          have hreindex : ∀ i ∈ active q, ∀ F : Fin n → ℝ,
              ∑ j ∈ I q i, F j = ∑ k ∈ Finset.range (rank q i + 1), F (q.s + 1 + (Fin.ofNat n k)) := by
            intro i hi F
            have hIi : I q i = (active q).filter (fun j => rank q j ≤ rank q i) := by simp [I, hi]
            have hri := (hrank_act i).1 hi
            rw [hIi]
            apply Finset.sum_nbij' (fun j => rank q j) (fun k => q.s + 1 + (Fin.ofNat n k))
            · intro j hj
              simp only [Finset.mem_filter] at hj
              simp only [Finset.mem_range]; omega
            · intro k hk
              simp only [Finset.mem_range] at hk
              simp only [Finset.mem_filter]
              rw [hrank_k k (by omega), hrank_act, hrank_k k (by omega)]
              omega
            · intro j hj
              rw [hofv]; abel
            · intro k hk
              simp only [Finset.mem_range] at hk
              exact hrank_k k (by omega)
            · intro j hj
              congr 1
              rw [hofv]; abel
          have harith1 : ∀ N L P : ℝ, 5 ≤ N → 2 * P = (N - 2) * (N - 1 - 2 * L) + 2 → 1/2 < P → N ≤ 2 * L → False := by
            intro N L P hN hP hP1 hL
            nlinarith [mul_nonneg (sub_nonneg.2 hL) (by linarith : (0:ℝ) ≤ N - 2)]
          have harith2 : ∀ N L P : ℝ, 5 ≤ N → 2 * P = (N - 2) * (N - 1 - 2 * L) + 2 → P < N - 1/2 → 2 * L + 4 ≤ N → False := by
            intro N L P hN hP hP1 hL
            nlinarith [mul_nonneg (sub_nonneg.2 hL) (by linarith : (0:ℝ) ≤ N - 2)]
          have hcardpart : q.L.card + q.U.card = n - 2 := by
            have h := congrArg Finset.card q.partition
            rw [Finset.card_union_of_disjoint q.disjoint] at h
            rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              Finset.card_pair (Ne.symm q.s_ne_root)]
          have hpis1 : q.pi (q.s - 1) = q.s := by
            have := (q.successor_iff (q.s - 1)).2 rfl; rwa [sub_add_cancel] at this
          have hone : (1 : Fin n) ≠ 0 := by
            intro h
            have := congrArg Fin.val h
            rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
            exact one_ne_zero this
          have hsLU : q.s ∉ q.L ∧ q.s ∉ q.U := by
            have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
            simpa using this
          have h0LU : (0 : Fin n) ∉ q.L ∧ (0 : Fin n) ∉ q.U := by
            have : (0 : Fin n) ∉ q.L ∪ q.U := by rw [q.partition]; simp
            simpa using this
          have hLU : ∀ i ∈ q.L, i ∉ q.U := fun i hi hu => Finset.disjoint_left.1 q.disjoint hi hu
          have hcase : ∀ i : Fin n, i ≠ q.s → i = 0 ∨ i ∈ q.L ∨ i ∈ q.U := by
            intro i hi
            by_cases h0 : i = 0
            · exact Or.inl h0
            · right
              have : i ∈ q.L ∪ q.U := by rw [q.partition]; simp [h0, hi]
              simpa using this
          have hact : ∀ j, j ∈ active q ↔ j ≠ q.s ∧ j ≠ q.s - 1 := by
            intro j; simp [active]
          have hpiact : ∀ j ∈ active q, q.pi j ≠ q.s := by
            intro j hj h
            rw [← hpis1] at h
            exact ((hact j).1 hj).2 (q.pi.injective h)
          -- polynomials
          obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ → ℝ, g = fun m b => ∑ k ∈ Finset.range m, b ^ k := ⟨_, rfl⟩
          have hgcont : ∀ m, Continuous (g m) := by intro m; rw [hg]; fun_prop
          have hg1 : ∀ m, g m 1 = m := by intro m; rw [hg]; simp
          have hgmul : ∀ m b, (1 - b) * g m b = 1 - b ^ m := by
            intro m b; rw [hg]; simp only
            have := geom_sum_mul b m
            linear_combination -this
          obtain ⟨Ps, hPs⟩ : ∃ Ps : ℝ → ℝ, Ps = fun b => ∑ k ∈ Finset.range (n - 1), g (k + 1) b
              - (q.L.card : ℝ) * g (n - 1) b - (q.U.card : ℝ) := ⟨_, rfl⟩
          obtain ⟨P, hP⟩ : ∃ P : Fin n → ℝ → ℝ, P = fun j b =>
              if j ∈ W q q.U q.U then 1 else if j ∈ W q q.L q.L then g (n - 1) b - g (n - 2) b
              else if j ∈ W q q.U q.L then 1 - g (n - 2) b
              else if j ∈ W q q.L q.U then g (n - 1) b
              else if j ∈ W q q.U (R n) then 1 - g (n - 1) b
              else if j ∈ W q (R n) q.L then - g (n - 2) b else 0 := ⟨_, rfl⟩
          obtain ⟨Qf, hQf⟩ : ∃ Qf : Fin n → ℝ → ℝ, Qf = fun i b => Ps b + ∑ j ∈ I q i, P j b := ⟨_, rfl⟩
          have hPcont : ∀ j, Continuous (P j) := by
            intro j; rw [hP]; simp only
            split_ifs <;> fun_prop
          have hPscont : Continuous Ps := by rw [hPs]; fun_prop
          have hQcont : ∀ i, Continuous (Qf i) := by intro i; rw [hQf]; fun_prop
          have hP1 : ∀ j, P j 1 = (alpha1 q j : ℝ) := by
            intro j
            have h1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
            have h2 : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; simp
            rw [hP]; simp only [hg1, h1, h2, alpha1]
            by_cases a1 : j ∈ W q q.U q.U
            · simp [a1]
            by_cases a2 : j ∈ W q q.L q.L
            · simp [a1, a2]; norm_num
            by_cases a3 : j ∈ W q q.U q.L
            · simp [a1, a2, a3] <;> ring
            by_cases a4 : j ∈ W q q.L q.U
            · simp [a1, a2, a3, a4]
            by_cases a5 : j ∈ W q q.U (R n)
            · simp [a1, a2, a3, a4, a5] <;> ring
            by_cases a6 : j ∈ W q (R n) q.L
            · simp [a1, a2, a3, a4, a5, a6] <;> ring
            simp [a1, a2, a3, a4, a5, a6]
          have hev : ∀ (F : ℝ → ℝ), Continuous F → ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), |F b - F 1| < 1/2 := by
            intro F hF
            have := (hF.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
            have h2 := Metric.tendsto_nhds.1 this (1/2) (by norm_num)
            filter_upwards [h2] with b hb
            rwa [Real.dist_eq] at hb
          have hevA := hev (fun b => g (n - 1) b - Ps b) ((hgcont _).sub hPscont)
          have hevB := hev (fun b => b * g (n - 2) b - (g (n - 1) b - Ps b))
            ((continuous_id.mul (hgcont _)).sub ((hgcont _).sub hPscont))
          have hevQ : ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), ∀ i ∈ active q, |Qf i b - Qf i 1| < 1/2 :=
            (Filter.eventually_all_finset _).2 (fun i _ => hev (Qf i) (hQcont i))
          have hflow : ∀ (G : Digraph n) (x : Fin n × Fin n → ℝ),
              ∑ i, outflow G x i = ∑ i, inflow G x i := by
            intro G x
            unfold outflow inflow
            rw [Finset.sum_fiberwise G.E (fun e => e.1) x, Finset.sum_fiberwise G.E (fun e => e.2) x]
          have hys : ∀ (G : Digraph n) (beta : ℝ) (x : Fin n × Fin n → ℝ) (y : Fin n → ℝ),
              WHCore G beta x y → (∀ i ∈ q.L, y i = 0) → (∀ i ∈ q.U, y i = beta - beta ^ (n - 1)) →
              (1 - beta) * (1 + (n - 1 : ℝ) * beta ^ (n - 1) + q.U.card * (beta - beta ^ (n - 1))
                + y q.s) = 1 - beta ^ n := by
            intro G beta x y hc hL hU
            obtain ⟨-, hy0, hbal, hout⟩ := hc
            have h1 : ∑ i, (outflow G x i - beta * inflow G x i) = 1 - beta ^ n := by
              rw [Finset.sum_congr rfl (fun i _ => hbal i)]
              simp
            have h2 : ∑ i, outflow G x i = 1 + (n - 1 : ℝ) * beta ^ (n - 1)
                + q.U.card * (beta - beta ^ (n - 1)) + y q.s := by
              have : ∀ i, outflow G x i = (if i = 0 then 1 else beta ^ (n - 1)) + (if i = 0 then 0 else y i) := by
                intro i; have := hout i; linarith
              rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
              have hA : ∑ i : Fin n, (if i = 0 then (1:ℝ) else beta ^ (n - 1)) = 1 + (n - 1 : ℝ) * beta ^ (n - 1) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
                rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
                simp only [if_true, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have : 1 ≤ n := NeZero.one_le
                push_cast [this]; ring
              have hB : ∑ i : Fin n, (if i = 0 then (0:ℝ) else y i) = q.U.card * (beta - beta ^ (n - 1)) + y q.s := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
                rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))]
                have hpart : Finset.univ.erase (0 : Fin n) = (q.L ∪ q.U) ∪ {q.s} := by
                  rw [q.partition]; ext i; simp only [Finset.mem_erase, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
                  by_cases h : i = q.s <;> simp [h, q.s_ne_root]
                have hdisj : Disjoint (q.L ∪ q.U) {q.s} := by
                  rw [q.partition]; simp
                rw [hpart, Finset.sum_union hdisj, Finset.sum_union q.disjoint,
                  Finset.sum_congr rfl hL, Finset.sum_congr rfl hU]
                simp; ring
              rw [hA, hB]; ring
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hflow G x] at h1
            rw [← h2]; linarith
          have hult' : ∀ᶠ beta : ℝ in nhdsWithin (1:ℝ) (Set.Iio 1), q.basis ∈ Gam G beta := hult
          obtain ⟨b, hGam, hA, hB, hQ⟩ := (hult'.and (hevA.and (hevB.and hevQ))).exists
          obtain ⟨hb0, hb1, x, y, ⟨hshape, hind, hcore, hxA, hyL, hyU⟩, ⟨-, hxnn, hybd⟩⟩ := hGam
          have hY := hys G b x y hcore hyL hyU
          obtain ⟨hxG, hy0, hbal, hout⟩ := hcore
          have hAeq : ∀ e, e ∉ q.arcs → x e = 0 := hxA
          have hmem : ∀ e, e ∈ q.arcs ↔ (∃ i, (i, q.pi i) = e) ∨ (∃ i, i ≠ q.s ∧ (i, q.pi (i-1)) = e) := by
            intro e; simp [Quadruple.arcs]
          have hYbd := hybd q.s q.s_ne_root
          have hsumn : 1 - b ^ n = (1 - b) * (1 + ∑ k ∈ Finset.range (n-1), b^(k+1)) := by
            have := hgmul n b
            rw [hg] at this; simp only at this
            have e : ∑ k ∈ Finset.range n, b^k = 1 + ∑ k ∈ Finset.range (n-1), b^(k+1) := by
              obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
              rw [hm, Finset.sum_range_succ']; simp; ring
            rw [← this, e]
          have hcastLU : (q.L.card : ℝ) + q.U.card = n - 2 := by
            have : q.L.card + q.U.card + 2 = n := by omega
            have : ((q.L.card + q.U.card + 2 : ℕ) : ℝ) = n := by exact_mod_cast this
            push_cast at this; linarith
          have h1b : (1 - b) ≠ 0 := by intro h; linarith
          have hyform : y q.s = ∑ k ∈ Finset.range (n-1), b^(k+1) - (q.L.card + 1) * b^(n-1) - q.U.card * b := by
            rw [hsumn] at hY
            have h := mul_left_cancel₀ h1b hY
            linear_combination h + b^(n-1) * hcastLU
          have hPsid : (1 - b) * Ps b = 1 - b ^ (n-1) - y q.s := by
            have h1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
            have e1 : (1 - b) * ∑ k ∈ Finset.range (n - 1), g (k + 1) b = ((n-1 : ℕ):ℝ) - ∑ k ∈ Finset.range (n-1), b^(k+1) := by
              rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => hgmul (k+1) b), Finset.sum_sub_distrib]; simp
            rw [h1] at e1
            have e2 := hgmul (n-1) b
            rw [hPs]; simp only
            rw [hyform]
            linear_combination e1 - (q.L.card:ℝ) * e2 - hcastLU
          obtain ⟨Zf, hZf⟩ : ∃ Zf : Fin n → ℝ, Zf = fun i => if i = q.s then 0 else x (i, q.pi (i - 1)) := ⟨_, rfl⟩
          have hOut : ∀ j, outflow G x j = x (j, q.pi j) + Zf j := by
            intro j
            unfold outflow
            have hm1 : (j, q.pi j) ∈ G.E.filter (fun e => e.1 = j) :=
              Finset.mem_filter.2 ⟨hsub ((hmem _).2 (Or.inl ⟨j, rfl⟩)), rfl⟩
            by_cases hj : j = q.s
            · rw [Finset.sum_eq_single (j, q.pi j)]
              · simp [hZf, hj]
              · intro e he hne
                rw [Finset.mem_filter] at he
                apply hAeq; rw [hmem]; rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
                · simp only at he; obtain ⟨-, rfl⟩ := he; exact hne rfl
                · simp only at he; exact hi (he.2.trans hj)
              · intro h; exact absurd hm1 h
            · have hm2 : (j, q.pi (j-1)) ∈ G.E.filter (fun e => e.1 = j) :=
                Finset.mem_filter.2 ⟨hsub ((hmem _).2 (Or.inr ⟨j, hj, rfl⟩)), rfl⟩
              have hne : (j, q.pi j) ≠ (j, q.pi (j-1)) := by
                intro h; simp only [Prod.mk.injEq, true_and] at h
                have := q.pi.injective h
                apply hone; have h3 : j - 1 + 1 = j := sub_add_cancel j 1
                rw [← this] at h3; exact add_eq_left.1 h3
              rw [Finset.sum_eq_add_of_mem _ _ hm1 hm2 hne]
              · simp [hZf, hj]
              · intro e he hne'
                rw [Finset.mem_filter] at he
                apply hAeq; rw [hmem]; rintro (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
                · simp only at he; obtain ⟨-, rfl⟩ := he; exact hne'.1 rfl
                · simp only at he; obtain ⟨-, rfl⟩ := he; exact hne'.2 rfl
          have hIn : ∀ j, inflow G x (q.pi j) = x (j, q.pi j) + Zf (j + 1) := by
            intro j
            unfold inflow
            have hm1 : (j, q.pi j) ∈ G.E.filter (fun e => e.2 = q.pi j) :=
              Finset.mem_filter.2 ⟨hsub ((hmem _).2 (Or.inl ⟨j, rfl⟩)), rfl⟩
            have key : ∀ e ∈ G.E.filter (fun e => e.2 = q.pi j), e ∈ q.arcs →
                e = (j, q.pi j) ∨ (e = (j + 1, q.pi j) ∧ j + 1 ≠ q.s) := by
              intro e he hea
              rw [Finset.mem_filter] at he
              rcases (hmem e).1 hea with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
              · left; simp only at he; rw [q.pi.injective he.2]
              · right; simp only at he
                have := q.pi.injective he.2
                have hi' : i = j + 1 := by rw [← this]; simp
                subst hi'
                refine ⟨?_, hi⟩
                simp
            by_cases hj : j + 1 = q.s
            · rw [Finset.sum_eq_single (j, q.pi j)]
              · simp [hZf, hj]
              · intro e he hne
                by_contra hx
                rcases key e he (by by_contra h'; exact hx (hAeq e h')) with h | h
                · exact hne h
                · exact h.2 hj
              · intro h; exact absurd hm1 h
            · have hm2 : (j + 1, q.pi j) ∈ G.E.filter (fun e => e.2 = q.pi j) := by
                refine Finset.mem_filter.2 ⟨hsub ((hmem _).2 (Or.inr ⟨j + 1, hj, ?_⟩)), rfl⟩
                simp
              have hne : (j, q.pi j) ≠ (j + 1, q.pi j) := by
                intro h; simp only [Prod.mk.injEq, and_true] at h
                apply hone; exact (add_eq_left.1 h.symm)
              rw [Finset.sum_eq_add_of_mem _ _ hm1 hm2 hne]
              · simp [hZf, hj]
              · intro e he hne'
                by_contra hx
                rcases key e he (by by_contra h'; exact hx (hAeq e h')) with h | h
                · exact hne'.1 h
                · exact hne'.2 h.1
          have hstep : ∀ j, Zf (j + 1) - Zf j = inflow G x (q.pi j) - outflow G x j := by
            intro j; rw [hIn, hOut]; ring
          have hba : b ^ (n - 1) = b * b ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
          have hbn : b ^ n = b * b ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
          have hout0 : outflow G x 0 = 1 := by have := hout 0; simpa using this
          have houtL : ∀ i ∈ q.L, outflow G x i = b * b ^ (n - 2) := by
            intro i hi
            have h0 : i ≠ 0 := fun h => h0LU.1 (h ▸ hi)
            have := hout i; simp [h0, hyL i hi] at this; rw [← hba]; linarith
          have houtU : ∀ i ∈ q.U, outflow G x i = b := by
            intro i hi
            have h0 : i ≠ 0 := fun h => h0LU.2 (h ▸ hi)
            have := hout i; simp [h0, hyU i hi] at this; linarith
          have houts : outflow G x q.s = b ^ (n - 1) + y q.s := by
            have := hout q.s; simp [q.s_ne_root] at this; linarith
          have hinL : ∀ i ∈ q.L, inflow G x i = b ^ (n - 2) := by
            intro i hi
            have h0 : i ≠ 0 := fun h => h0LU.1 (h ▸ hi)
            have := hbal i; simp [h0] at this
            rw [houtL i hi] at this
            have : b * (inflow G x i - b ^ (n - 2)) = 0 := by linarith
            rcases mul_eq_zero.1 this with h | h
            · linarith
            · linarith
          have hinU : ∀ i ∈ q.U, inflow G x i = 1 := by
            intro i hi
            have h0 : i ≠ 0 := fun h => h0LU.2 (h ▸ hi)
            have := hbal i; simp [h0] at this
            rw [houtU i hi] at this
            have : b * (inflow G x i - 1) = 0 := by linarith
            rcases mul_eq_zero.1 this with h | h
            · linarith
            · linarith
          have hin0 : inflow G x 0 = b * b ^ (n - 2) := by
            have := hbal 0; simp at this
            rw [hout0, hbn] at this
            have : b * (inflow G x 0 - b ^ (n - 1)) = 0 := by linarith
            rcases mul_eq_zero.1 this with h | h
            · linarith
            · rw [← hba]; linarith
          -- y in terms of polynomials
          have hG1 := hgmul (n - 1) b
          have hG2 := hgmul (n - 2) b
          have hyQ : y q.s = (1 - b) * (g (n - 1) b - Ps b) := by
            linear_combination hPsid - hG1
          have h1b' : 0 < 1 - b := by linarith
          have hy_lo : 0 ≤ g (n - 1) b - Ps b := by
            by_contra h; push_neg at h
            have := mul_neg_of_pos_of_neg h1b' h; linarith [hYbd.1]
          have hy_hi : g (n - 1) b - Ps b ≤ b * g (n - 2) b := by
            by_contra h; push_neg at h
            have h2 : (1 - b) * (b * g (n - 2) b) < (1 - b) * (g (n - 1) b - Ps b) :=
              mul_lt_mul_of_pos_left h h1b'
            have h3 : (1 - b) * (b * g (n - 2) b) = b - b ^ (n - 1) := by
              rw [hba]; linear_combination b * hG2
            linarith [hYbd.2]
          have hgauss : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, ((k:ℝ) + 1) = m * (m + 1) := by
            intro m; induction m with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ]; push_cast; linear_combination ih
          have hn1R : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hn2R : ((n - 2 : ℕ) : ℝ) = n - 2 := by rw [Nat.cast_sub (by omega)]; simp
          have hPs1 : 2 * Ps 1 = ((n:ℝ) - 1) * n - 2 * q.L.card * (n - 1) - 2 * q.U.card := by
            have := hgauss (n - 1)
            rw [hn1R] at this
            rw [hPs]; simp only [hg1, hn1R]; push_cast
            linear_combination this
          have hA' : |(g (n - 1) b - Ps b) - (((n:ℝ) - 1) - Ps 1)| < 1/2 := by
            simpa [hg1, hn1R] using hA
          have hB' : |(b * g (n - 2) b - (g (n - 1) b - Ps b)) - (((n:ℝ) - 2) - (((n:ℝ) - 1) - Ps 1))| < 1/2 := by
            simpa [hg1, hn1R, hn2R] using hB
          have hPsr : 1/2 < Ps 1 ∧ Ps 1 < n - 1/2 := by
            constructor
            · have := (abs_lt.1 hB').2; linarith
            · have := (abs_lt.1 hA').2; linarith
          have hnR : (5:ℝ) ≤ n := by exact_mod_cast hn
          have hPs1' : 2 * Ps 1 = ((n:ℝ) - 2) * ((n:ℝ) - 1 - 2 * q.L.card) + 2 := by
            linear_combination hPs1 - 2 * hcastLU
          have hl1 : 2 * q.L.card + 1 ≤ n := by
            by_contra h; push_neg at h
            have h' : (n:ℝ) ≤ 2 * q.L.card := by exact_mod_cast (by omega : n ≤ 2 * q.L.card)
            exact harith1 _ _ _ hnR hPs1' hPsr.1 h'
          have hl2 : n ≤ 2 * q.L.card + 3 := by
            by_contra h; push_neg at h
            have h' : 2 * (q.L.card:ℝ) + 4 ≤ n := by exact_mod_cast (by omega : 2 * q.L.card + 4 ≤ n)
            exact harith2 _ _ _ hnR hPs1' hPsr.2 h'
          have hcards : q.U.card = (n - 2) / 2 ∧ q.L.card = (n - 1) / 2 := by
            rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
            · constructor <;> omega
            · by_cases hlm : q.L.card = m
              · constructor <;> omega
              · exfalso
                have hl : q.L.card + 1 = m := by omega
                have hu : q.U.card = m := by omega
                have hm2 : 2 ≤ m := by omega
                have hn1 : n - 1 = 2 * m := by omega
                have := hpairpos m b hm2 hb0 hb1
                rw [hn1] at hyform
                have hlR : (q.L.card : ℝ) + 1 = m := by exact_mod_cast hl
                have huR : (q.U.card : ℝ) = m := by exact_mod_cast hu
                rw [hlR, huR] at hyform
                linarith [hYbd.1]
          have hPsalpha : Ps 1 = (alphaS n : ℝ) ∧ (n:ℝ) - 1 - Ps 1 ≥ 2 := by
            rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
            · have hLm : q.L.card = m - 1 := by omega
              have hm3 : 3 ≤ m := by omega
              have hLR : (q.L.card : ℝ) = m - 1 := by rw [hLm, Nat.cast_sub (by omega)]; simp
              have hnm : (n:ℝ) = m + m := by exact_mod_cast hm
              have h2 : 2 * Ps 1 = 2 * m := by rw [hPs1', hLR, hnm]; ring
              have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm3
              unfold alphaS
              rw [if_pos ⟨m, hm⟩, show n / 2 = m by omega]
              push_cast
              constructor <;> linarith
            · have hLm : q.L.card = m := by omega
              have hm2 : 2 ≤ m := by omega
              have hLR : (q.L.card : ℝ) = m := by rw [hLm]
              have hnm : (n:ℝ) = 2 * m + 1 := by exact_mod_cast hm
              have h2 : 2 * Ps 1 = 2 := by rw [hPs1', hLR, hnm]; ring
              have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm2
              unfold alphaS
              rw [if_neg (Nat.not_even_iff_odd.2 ⟨m, hm⟩)]
              push_cast
              constructor <;> linarith
          have hGP : 3/2 < g (n - 1) b - Ps b := by
            have := (abs_lt.1 hA').1; linarith [hPsalpha.2]
          have hF3 : x (q.s, q.pi q.s) ≤ inflow G x (q.pi q.s) := by
            unfold inflow
            apply Finset.single_le_sum (f := x) (fun e he => hxnn e (Finset.mem_filter.1 he).1)
            rw [Finset.mem_filter]; exact ⟨hsub ((hmem _).2 (Or.inl ⟨_, rfl⟩)), rfl⟩
          have hxs : x (q.s, q.pi q.s) = b ^ (n - 1) + y q.s := by
            have := hOut q.s; simp [hZf] at this; linarith [houts]
          have hypos : 0 < y q.s := by rw [hyQ]; exact mul_pos h1b' (by linarith)
          have hpis : q.pi q.s ∈ q.U := by
            rcases hcase _ (q.fixedPointFree q.s) with h | h | h
            · exfalso; rw [hxs, h, hin0, ← hba] at hF3
              linarith only [hF3, hypos]
            · exfalso; rw [hxs, hinL _ h, hba] at hF3
              have ha'1 : b ^ (n - 2) ≤ 1 := pow_le_one₀ hb0.le hb1.le
              have h5 : y q.s ≤ (1 - b) * 1 := by nlinarith only [hF3, ha'1, h1b']
              rw [hyQ] at h5
              have := le_of_mul_le_mul_left h5 h1b'
              linarith only [this, hGP]
            · exact h
          refine ⟨hcards, hpis, ?_⟩
          have hDs : Zf (q.s + 1) = (1 - b) * Ps b := by
            have := hstep q.s
            have hZs : Zf q.s = 0 := by simp [hZf]
            rw [hZs, hinU _ hpis, houts] at this
            linarith only [this, hPsid]
          have hG1' : (1 - b) * g (n - 1) b = 1 - b * b ^ (n - 2) := by rw [hG1, hba]
          have hUnot : ∀ v ∈ q.U, v ∉ q.L ∧ v ≠ 0 := fun v hv => ⟨fun h => hLU v h hv, fun h => h0LU.2 (h ▸ hv)⟩
          have hLnot : ∀ v ∈ q.L, v ∉ q.U ∧ v ≠ 0 := fun v hv => ⟨hLU v hv, fun h => h0LU.1 (h ▸ hv)⟩
          have hDj : ∀ j ∈ active q, inflow G x (q.pi j) - outflow G x j = (1 - b) * P j b := by
            intro j hj
            have hjs := (hact j).1 hj
            have hpj := hpiact j hj
            rcases hcase j hjs.1 with h0 | hL | hU <;> rcases hcase (q.pi j) hpj with p0 | pL | pU
            · exact absurd (p0.trans h0.symm) (q.fixedPointFree j)
            · have hPj : P j b = - g (n - 2) b := by
                subst h0; simp [hP, W, R, hj, pL, (hLnot _ pL).1, h0LU.1, h0LU.2]
              rw [hPj, hinL _ pL, h0, hout0]; linear_combination hG2
            · have hPj : P j b = 0 := by
                subst h0; simp [hP, W, R, hj, pU, (hUnot _ pU).1, (hUnot _ pU).2, h0LU.1, h0LU.2]
              rw [hPj, hinU _ pU, h0, hout0]; ring
            · have hPj : P j b = 0 := by
                simp [hP, W, R, hj, hL, p0, (hLnot _ hL).1, (hLnot _ hL).2, h0LU.1, h0LU.2]
              rw [hPj, p0, hin0, houtL _ hL]; ring
            · have hPj : P j b = g (n - 1) b - g (n - 2) b := by
                simp [hP, W, R, hj, hL, pL, (hLnot _ hL).1, (hLnot _ pL).1]
              rw [hPj, hinL _ pL, houtL _ hL]; linear_combination -hG1' + hG2
            · have hPj : P j b = g (n - 1) b := by
                simp [hP, W, R, hj, hL, pU, (hLnot _ hL).1, (hUnot _ pU).1]
              rw [hPj, hinU _ pU, houtL _ hL]; linear_combination -hG1'
            · have hPj : P j b = 1 - g (n - 1) b := by
                simp [hP, W, R, hj, hU, p0, (hUnot _ hU).1, (hUnot _ hU).2, h0LU.1, h0LU.2]
              rw [hPj, p0, hin0, houtU _ hU]; linear_combination hG1'
            · have hPj : P j b = 1 - g (n - 2) b := by
                simp [hP, W, R, hj, hU, pL, (hUnot _ hU).1, (hLnot _ pL).1]
              rw [hPj, hinL _ pL, houtU _ hU]; linear_combination hG2
            · have hPj : P j b = 1 := by
                simp [hP, W, R, hj, hU, pU]
              rw [hPj, hinU _ pU, houtU _ hU]; ring
          have htele : ∀ i ∈ active q, Zf (i + 1) = Zf (q.s + 1) + ∑ j ∈ I q i, (Zf (j + 1) - Zf j) := by
            intro i hi
            rw [hreindex i hi (fun j => Zf (j + 1) - Zf j)]
            have hsucc : ∀ k : ℕ, Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
              intro k; apply Fin.ext
              rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_one', Nat.add_mod]
            obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun k => Zf (q.s + 1 + Fin.ofNat n k) := ⟨_, rfl⟩
            have hc : ∀ k ∈ Finset.range (rank q i + 1),
                Zf (q.s + 1 + Fin.ofNat n k + 1) - Zf (q.s + 1 + Fin.ofNat n k) = F (k + 1) - F k := by
              intro k _; simp only [hF, hsucc, add_assoc]
            rw [Finset.sum_congr rfl hc, Finset.sum_range_sub, hF]
            simp only [hsucc, hofv]
            have h0 : Fin.ofNat n 0 = 0 := by apply Fin.ext; simp
            rw [h0, add_zero]
            have : q.s + 1 + (i - (q.s + 1) + 1) = i + 1 := by abel
            rw [this]; ring
          intro i hi
          have hIact : ∀ j ∈ I q i, j ∈ active q := by
            intro j hj; simp only [I, hi, if_true, Finset.mem_filter] at hj; exact hj.1
          have hz0 : 0 ≤ Zf (i + 1) := by
            have hne : i + 1 ≠ q.s := fun h => ((hact i).1 hi).2 (eq_sub_of_add_eq h)
            simp only [hZf, hne, if_false]
            apply hxnn; apply hsub; rw [hmem]; right
            exact ⟨i + 1, hne, by simp⟩
          have hZ : Zf (i + 1) = (1 - b) * Qf i b := by
            rw [htele i hi, hDs, hQf]; simp only
            rw [mul_add, Finset.mul_sum]; congr 1
            apply Finset.sum_congr rfl; intro j hj
            rw [hstep, hDj j (hIact j hj)]
          have hQb : 0 ≤ Qf i b := by
            by_contra h; push_neg at h
            have := mul_neg_of_pos_of_neg h1b' h; linarith only [this, hZ, hz0]
          have hQ1 := hQ i hi
          have hQ1val : Qf i 1 = ((alphaS n + ∑ j ∈ I q i, alpha1 q j : ℤ) : ℝ) := by
            rw [hQf]; simp only; push_cast; rw [hPsalpha.1]; simp [hP1]
          by_contra hneg; push_neg at hneg
          have h1 : (alphaS n + ∑ j ∈ I q i, alpha1 q j : ℤ) ≤ -1 := by omega
          have h2 : ((alphaS n + ∑ j ∈ I q i, alpha1 q j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
          rw [hQ1val] at hQ1
          linarith only [(abs_lt.1 hQ1).2, h2, hQb]
        · rintro ⟨hcards, hpis, hsum⟩
          have hone : (1 : Fin n) ≠ 0 := by
            intro h
            have := congrArg Fin.val h
            rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
            exact one_ne_zero this
          have hloop : ∀ i, (i, i) ∉ q.arcs := by
            intro i hi
            simp [Quadruple.arcs] at hi
            rcases hi with h | ⟨h1, h2⟩
            · exact q.fixedPointFree i h
            · have h3 : q.pi (i-1) = (i-1) + 1 := by rw [sub_add_cancel]; exact h2
              have h4 := (q.successor_iff (i-1)).1 h3
              exact h1 (sub_left_injective h4)
          have hcardA : q.arcs.card = 2 * n - 1 := by
            unfold Quadruple.arcs
            rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_image_of_injective,
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            · omega
            · intro i j h; simpa using congrArg Prod.fst h
            · intro i j h; simpa using congrArg Prod.fst h
            · rw [Finset.disjoint_left]
              intro e he he'
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at he he'
              obtain ⟨i, rfl⟩ := he
              obtain ⟨j, -, hj⟩ := he'
              simp only [Prod.mk.injEq] at hj
              obtain ⟨rfl, h2⟩ := hj
              have := q.pi.injective h2
              apply hone
              have h3 : j - 1 + 1 = j := sub_add_cancel j 1
              rw [this] at h3
              exact (add_eq_left.1 h3)
          have hshape : ∀ G : Digraph n, q.arcs ⊆ G.E → Basis.Shape G q.basis := by
            intro G hsub
            have hsLU : q.s ∉ q.L ∧ q.s ∉ q.U := by
              have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
              simpa using this
            refine ⟨hsub, ?_, ?_, ?_, q.disjoint, ?_⟩
            · show {q.s} ∪ q.L ∪ q.U = Finset.univ.erase 0
              rw [Finset.union_assoc, q.partition]
              ext i; by_cases h : i = q.s <;> simp [h, q.s_ne_root]
            · show Disjoint {q.s} q.L
              simpa using hsLU.1
            · show Disjoint {q.s} q.U
              simpa using hsLU.2
            · show (q.arcs.image Sum.inl ∪ ({q.s} : Finset (Fin n)).image Sum.inr).card = 2 * n
              rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
                Finset.card_image_of_injective _ Sum.inr_injective, hcardA, Finset.card_singleton]
              · omega
              · rw [Finset.disjoint_left]; intro e he he'
                simp at he he'
                obtain ⟨a, b, -, rfl⟩ := he
                simp at he'
          have hind : ∀ b : ℝ, 0 < b → b < 1 → IsIndependent b q.basis := by
            intro b hb0 hb1
            classical
            have hone : (1 : Fin n) ≠ 0 := by
              intro h
              have := congrArg Fin.val h
              rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
              exact one_ne_zero this
            unfold IsIndependent
            rw [Fintype.linearIndependent_iff]
            intro g hg
            let G' : (Fin n × Fin n) ⊕ Fin n → ℝ := fun z => if h : z ∈ q.basis.vars then g ⟨z, h⟩ else 0
            have hGg : ∀ z : q.basis.vars, G' z.1 = g z := by
              intro z; simp [G', z.2]
            have hrow0 : ∀ r, ∑ z ∈ q.basis.vars, G' z * WHColumn b z r = 0 := by
              intro r
              have := congrFun hg r
              rw [Finset.sum_apply, Pi.zero_apply] at this
              rw [← Finset.sum_coe_sort]
              rw [← this]
              apply Finset.sum_congr rfl
              intro z _
              rw [hGg z]; simp
            have hdisjV : Disjoint (q.arcs.image Sum.inl) (({q.s} : Finset (Fin n)).image (Sum.inr (α := Fin n × Fin n))) := by
              rw [Finset.disjoint_left]; intro e he he'
              simp only [Finset.mem_image] at he he'
              obtain ⟨a, -, rfl⟩ := he
              obtain ⟨c, -, hc⟩ := he'
              cases hc
            have hdisjA : Disjoint (Finset.univ.image (fun i => (i, q.pi i)))
                ((Finset.univ.erase q.s).image (fun i => (i, q.pi (i - 1)))) := by
              rw [Finset.disjoint_left]
              intro e he he'
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at he he'
              obtain ⟨i, rfl⟩ := he
              obtain ⟨j, -, hj⟩ := he'
              simp only [Prod.mk.injEq] at hj
              obtain ⟨rfl, h2⟩ := hj
              have := q.pi.injective h2
              apply hone
              have h3 : j - 1 + 1 = j := sub_add_cancel j 1
              rw [this] at h3
              exact (add_eq_left.1 h3)
            set X : Fin n → ℝ := fun j => G' (Sum.inl (j, q.pi j)) with hXdef
            set Y' : Fin n → ℝ := fun j => G' (Sum.inl (j, q.pi (j - 1))) with hYdef
            set Z : Fin n → ℝ := fun j => if j = q.s then 0 else Y' j with hZdef
            set w : ℝ := G' (Sum.inr q.s) with hwdef
            have hrow : ∀ r, ∑ j, X j * WHColumn b (Sum.inl (j, q.pi j)) r
                + ∑ j, Z j * WHColumn b (Sum.inl (j, q.pi (j - 1))) r
                + w * WHColumn b (Sum.inr q.s) r = 0 := by
              intro r
              have h := hrow0 r
              have hv : q.basis.vars = q.arcs.image Sum.inl ∪ ({q.s} : Finset (Fin n)).image Sum.inr := rfl
              rw [hv, Finset.sum_union hdisjV, Finset.sum_image (fun a _ c _ h => Sum.inl_injective h),
                Finset.sum_image (fun a _ c _ h => Sum.inr_injective h), Finset.sum_singleton] at h
              unfold Quadruple.arcs at h
              rw [Finset.sum_union hdisjA, Finset.sum_image (fun a _ c _ h => by simpa using congrArg Prod.fst h),
                Finset.sum_image (fun a _ c _ h => by simpa using congrArg Prod.fst h)] at h
              have hs : ∑ j ∈ Finset.univ.erase q.s, G' (Sum.inl (j, q.pi (j - 1))) * WHColumn b (Sum.inl (j, q.pi (j - 1))) r
                  = ∑ j, Z j * WHColumn b (Sum.inl (j, q.pi (j - 1))) r := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q.s)]
                simp only [hZdef, if_true, zero_mul, add_zero]
                apply Finset.sum_congr rfl
                intro j hj
                rw [if_neg (Finset.ne_of_mem_erase hj)]
              rw [hs] at h
              exact h
            have hout : ∀ i, X i + Z i = if i = q.s then w else 0 := by
              intro i
              have h := hrow (Sum.inr i)
              simp only [WHColumn] at h
              simp [Finset.sum_ite_eq', Finset.mem_univ] at h
              by_cases hi : i = q.s
              · subst hi; simp at h ⊢; linarith
              · rw [if_neg hi]; rw [if_neg (Ne.symm hi)] at h; linarith
            have hbal : ∀ k, (X (q.pi k) + Z (q.pi k)) - b * (X k + Z (k + 1)) = 0 := by
              intro k
              have h := hrow (Sum.inl (q.pi k))
              simp only [WHColumn, mul_sub, Finset.sum_sub_distrib, mul_zero, add_zero] at h
              have e1 : ∑ j, X j * (if j = q.pi k then (1:ℝ) else 0) = X (q.pi k) := by simp
              have e2 : ∑ j, X j * (b * if q.pi j = q.pi k then (1:ℝ) else 0) = b * X k := by
                simp [Finset.sum_ite_eq', mul_comm]
              have e3 : ∑ j, Z j * (if j = q.pi k then (1:ℝ) else 0) = Z (q.pi k) := by simp
              have e4 : ∑ j, Z j * (b * if q.pi (j - 1) = q.pi k then (1:ℝ) else 0) = b * Z (k + 1) := by
                have : ∀ j, (q.pi (j - 1) = q.pi k) ↔ j = k + 1 := by
                  intro j; rw [Equiv.apply_eq_iff_eq, sub_eq_iff_eq_add]
                simp only [this]
                simp [Finset.sum_ite_eq', mul_comm]
              rw [e1, e2, e3, e4] at h
              linarith
            have hshift : ∑ k, Z (k + 1) = ∑ k, Z k := Equiv.sum_comp (Equiv.addRight 1) Z
            have hw : w = 0 := by
              have h1 : ∑ k, (X (q.pi k) + Z (q.pi k)) = ∑ k, b * (X k + Z (k + 1)) := by
                apply Finset.sum_congr rfl; intro k _; linarith [hbal k]
              have h2 : ∑ k, (X (q.pi k) + Z (q.pi k)) = w := by
                rw [Equiv.sum_comp q.pi (fun v => X v + Z v)]
                simp only [hout]; simp
              have h3 : ∑ k, b * (X k + Z (k + 1)) = b * w := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
                simp only [hout]; simp
              have : (1 - b) * w = 0 := by linarith
              rcases mul_eq_zero.1 this with h | h
              · linarith
              · exact h
            have hout' : ∀ i, X i = - Z i := by
              intro i; have := hout i; split_ifs at this <;> linarith
            have hstep : ∀ k, Z (k + 1) = Z k := by
              intro k
              have h := hbal k
              rw [hout (q.pi k), hw] at h
              simp only [ite_self] at h
              have h2 : b * (X k + Z (k + 1)) = 0 := by linarith
              rcases mul_eq_zero.1 h2 with h3 | h3
              · linarith
              · rw [hout' k] at h3; linarith
            have hZs : Z q.s = 0 := by simp [hZdef]
            have hZm : ∀ m : ℕ, ∀ i : Fin n, (i - q.s).val = m → Z i = 0 := by
              intro m
              induction m with
              | zero =>
                intro i hi
                have : i - q.s = 0 := Fin.ext hi
                rw [sub_eq_zero] at this; rw [this]; exact hZs
              | succ m ih =>
                intro i hi
                have hne : i - q.s ≠ 0 := by intro h; rw [h] at hi; simp at hi
                have h1 : ((i - 1) - q.s).val = m := by
                  have : (i - 1) - q.s = (i - q.s) - 1 := by abel
                  rw [this, Fin.val_sub_one_of_ne_zero hne, hi]; rfl
                have := hstep (i - 1)
                rw [sub_add_cancel] at this
                rw [this]; exact ih _ h1
            have hZ0 : ∀ i, Z i = 0 := fun i => hZm _ i rfl
            have hX0 : ∀ i, X i = 0 := by intro i; rw [hout' i, hZ0 i, neg_zero]
            intro z
            rw [← hGg z]
            obtain ⟨z, hz⟩ := z
            have hv : q.basis.vars = q.arcs.image Sum.inl ∪ ({q.s} : Finset (Fin n)).image Sum.inr := rfl
            rw [hv] at hz
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hz
            rcases hz with ⟨e, he, rfl⟩ | ⟨c, rfl, rfl⟩
            · unfold Quadruple.arcs at he
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at he
              rcases he with ⟨j, rfl⟩ | ⟨j, ⟨hj, -⟩, rfl⟩
              · exact hX0 j
              · have := hZ0 j
                simp only [hZdef, if_neg hj] at this
                exact this
            · exact hw
          obtain ⟨ys, hys⟩ : ∃ ys : ℝ → ℝ, ys = fun b => ∑ k ∈ Finset.range (n - 1), b ^ (k + 1)
              - ((q.L.card : ℝ) + 1) * b ^ (n - 1) - (q.U.card : ℝ) * b := ⟨_, rfl⟩
          obtain ⟨y, hy⟩ : ∃ y : ℝ → Fin n → ℝ, y = fun b i => if i ∈ q.U then b - b ^ (n - 1) else if i = q.s then ys b else 0 := ⟨_, rfl⟩
          obtain ⟨c, hc⟩ : ∃ c : ℝ → Fin n → ℝ, c = fun b i => if i = 0 then 1 else b ^ (n - 1) + y b i := ⟨_, rfl⟩
          obtain ⟨d, hd⟩ : ∃ d : ℝ → Fin n → ℝ, d = fun b v => if v = 0 then b ^ (n - 1) else (b ^ (n - 1) + y b v) / b := ⟨_, rfl⟩
          obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → Fin n → ℝ, Z = fun b i => ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j - q.s).val < (i - q.s).val), (d b (q.pi j) - c b j) := ⟨_, rfl⟩
          obtain ⟨X, hX⟩ : ∃ X : ℝ → Fin n → ℝ, X = fun b i => c b i - Z b i := ⟨_, rfl⟩
          obtain ⟨x, hx⟩ : ∃ x : ℝ → Fin n × Fin n → ℝ, x = fun b e => if e.2 = q.pi e.1 then X b e.1
              else if e.1 ≠ q.s ∧ e.2 = q.pi (e.1 - 1) then Z b e.1 else 0 := ⟨_, rfl⟩
          have hcore : ∀ b : ℝ, 0 < b → b < 1 → WHCore ⟨q.arcs, hloop⟩ b (x b) (y b) := by
            intro b hb0 hb1
            have hn2 : 2 ≤ n := by omega
            have hb : b ≠ 0 := hb0.ne'
            have hone : (1 : Fin n) ≠ 0 := by
              intro h
              have := congrArg Fin.val h
              rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
              exact one_ne_zero this
            have hsLU : q.s ∉ q.L ∧ q.s ∉ q.U := by
              have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
              simpa using this
            have h0LU : (0 : Fin n) ∉ q.L ∧ (0 : Fin n) ∉ q.U := by
              have : (0 : Fin n) ∉ q.L ∪ q.U := by rw [q.partition]; simp
              simpa using this
            have hcardpart : q.L.card + q.U.card = n - 2 := by
              have h := congrArg Finset.card q.partition
              rw [Finset.card_union_of_disjoint q.disjoint] at h
              rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Finset.card_pair (Ne.symm q.s_ne_root)]
            have hcardR : (q.L.card : ℝ) + q.U.card = n - 2 := by
              have : ((q.L.card + q.U.card : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by rw [hcardpart]
              push_cast [Nat.cast_sub hn2] at this; linarith
            set a := b ^ (n - 1) with ha
            have ey : ∀ i, y b i = if i ∈ q.U then b - a else if i = q.s then ys b else 0 := fun i => by rw [hy]
            have ec : ∀ i, c b i = if i = 0 then 1 else a + y b i := fun i => by rw [hc]
            have ed : ∀ v, d b v = if v = 0 then a else (a + y b v) / b := fun v => by rw [hd]
            have eZ : ∀ i, Z b i = ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j - q.s).val < (i - q.s).val),
                (d b (q.pi j) - c b j) := fun i => by rw [hZ]
            have eX : ∀ i, X b i = c b i - Z b i := fun i => by rw [hX]
            have ex : ∀ e, x b e = if e.2 = q.pi e.1 then X b e.1
                  else if e.1 ≠ q.s ∧ e.2 = q.pi (e.1 - 1) then Z b e.1 else 0 := fun e => by rw [hx]
            have ys_eq : ys b = ∑ k ∈ Finset.range (n - 1), b ^ (k + 1)
                  - ((q.L.card : ℝ) + 1) * a - (q.U.card : ℝ) * b := by rw [hys]
            have hy0 : y b 0 = 0 := by rw [ey]; simp [h0LU.2, Ne.symm q.s_ne_root]
            have hsub1 : ∀ i : Fin n, i - 1 ≠ i := by
              intro i h
              apply hone
              have : i - 1 + 1 = i + 1 := by rw [h]
              rw [sub_add_cancel] at this
              exact (add_eq_left.1 this.symm)
            have hxX : ∀ i, x b (i, q.pi i) = X b i := by intro i; rw [ex]; simp
            have hxZ : ∀ i, i ≠ q.s → x b (i, q.pi (i - 1)) = Z b i := by
              intro i hi
              have : q.pi (i - 1) ≠ q.pi i := fun h => hsub1 i (q.pi.injective h)
              rw [ex]; simp [this, hi]
            have hZs : Z b q.s = 0 := by rw [eZ]; simp
            have harcsum : ∀ f : Fin n × Fin n → ℝ, ∑ e ∈ q.arcs, f e =
                ∑ i, f (i, q.pi i) + ∑ i ∈ Finset.univ.erase q.s, f (i, q.pi (i - 1)) := by
              intro f
              unfold Quadruple.arcs
              rw [Finset.sum_union, Finset.sum_image, Finset.sum_image]
              · intro i _ j _ h; simpa using congrArg Prod.fst h
              · intro i _ j _ h; simpa using congrArg Prod.fst h
              · rw [Finset.disjoint_left]
                intro e he he'
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase] at he he'
                obtain ⟨i, rfl⟩ := he
                obtain ⟨j, -, hj⟩ := he'
                simp only [Prod.mk.injEq] at hj
                obtain ⟨rfl, h2⟩ := hj
                exact hsub1 j (q.pi.injective h2)
            have hout : ∀ i, outflow ⟨q.arcs, hloop⟩ (x b) i = c b i := by
              intro i
              unfold outflow
              simp only
              rw [Finset.sum_filter, harcsum]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mem_erase, ne_eq, and_true]
              rw [hxX, eX]
              by_cases hi : i = q.s
              · subst hi; simp [hZs]
              · rw [if_pos hi, hxZ i hi]; ring
            have hin : ∀ w, inflow ⟨q.arcs, hloop⟩ (x b) (q.pi w) =
                X b w + (if w + 1 = q.s then 0 else Z b (w + 1)) := by
              intro w
              unfold inflow
              simp only
              rw [Finset.sum_filter, harcsum]
              have h1 : ∀ j, (if (j, q.pi j).2 = q.pi w then x b (j, q.pi j) else 0) =
                  if j = w then x b (j, q.pi j) else 0 := by
                intro j; simp [q.pi.injective.eq_iff]
              have h2 : ∀ j, (if (j, q.pi (j - 1)).2 = q.pi w then x b (j, q.pi (j - 1)) else 0) =
                  if j = w + 1 then x b (j, q.pi (j - 1)) else 0 := by
                intro j; simp [q.pi.injective.eq_iff, sub_eq_iff_eq_add]
              rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_congr rfl (fun j _ => h2 j)]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mem_erase, ne_eq, and_true]
              rw [hxX]
              by_cases hw : w + 1 = q.s
              · simp [hw]
              · rw [if_neg hw, if_pos hw, hxZ _ hw]
            -- telescoping
            set D : Fin n → ℝ := fun j => d b (q.pi j) - c b j with hD
            have hrinj : ∀ i j : Fin n, (i - q.s).val = (j - q.s).val → i = j := by
              intro i j h; exact sub_left_injective (Fin.ext h)
            have htel : ∀ w, w + 1 ≠ q.s → Z b (w + 1) = Z b w + D w := by
              intro w hw
              have hr : (w + 1 - q.s).val = (w - q.s).val + 1 := by
                have e1 : w + 1 - q.s = (w - q.s) + 1 := by abel
                rw [e1, Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega)]
                apply Nat.mod_eq_of_lt
                have hlt := (w - q.s).isLt
                by_contra hc'
                have heq : (w - q.s).val + 1 = n := by omega
                apply hw
                have : w + 1 - q.s = 0 := by
                  rw [e1]; apply Fin.ext
                  rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega), heq, Nat.mod_self]; rfl
                exact sub_eq_zero.1 this
              rw [eZ, eZ, hr]
              have hset : Finset.univ.filter (fun j : Fin n => (j - q.s).val < (w - q.s).val + 1) =
                  insert w (Finset.univ.filter (fun j : Fin n => (j - q.s).val < (w - q.s).val)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro h
                  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
                  · exact Or.inr h
                  · exact Or.inl (hrinj _ _ h)
                · rintro (rfl | h) <;> omega
              rw [hset, Finset.sum_insert (by simp)]
              ring
            have hsumD : ∑ j, D j = 0 := by
              have hsd : ∑ j, D j = ∑ v, d b v - ∑ j, c b j := by
                simp only [hD, Finset.sum_sub_distrib]
                rw [Equiv.sum_comp q.pi (d b)]
              have hc' : ∀ j, c b j = (a + y b j) + (if j = 0 then 1 - a else 0) := by
                intro j; rw [ec]; by_cases h : j = 0
                · subst h; simp [hy0]
                · simp [h]
              have hd' : ∀ j, d b j = (a + y b j) / b + (if j = 0 then a - a / b else 0) := by
                intro j; rw [ed]; by_cases h : j = 0
                · subst h; simp [hy0]
                · simp [h]
              have hsy : ∑ j, y b j = q.U.card * (b - a) + ys b := by
                simp only [ey]
                rw [Finset.sum_ite]
                simp [Finset.filter_mem_eq_inter, hsLU.2]; ring
              have hgeom : (∑ k ∈ Finset.range (n - 1), b ^ k) * (b - 1) = a - 1 := geom_sum_mul b (n - 1)
              have hG : ∑ k ∈ Finset.range (n - 1), b ^ (k + 1) = b * ∑ k ∈ Finset.range (n - 1), b ^ k := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
              rw [hsd, Finset.sum_congr rfl (fun j _ => hc' j), Finset.sum_congr rfl (fun j _ => hd' j)]
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              rw [hsy, ys_eq, hG]
              set g := ∑ k ∈ Finset.range (n - 1), b ^ k
              have hLc : (q.L.card : ℝ) = n - 2 - q.U.card := by linarith
              rw [hLc]
              field_simp
              linear_combination (-b) * hgeom
            have htot : Z b (q.s - 1) = c b (q.s - 1) - d b (q.pi (q.s - 1)) := by
              have hr : (q.s - 1 - q.s).val = n - 1 := by
                have e1 : (q.s - 1 - q.s) + 1 = 0 := by abel
                have hlt := (q.s - 1 - q.s).isLt
                have h2 := congrArg Fin.val e1
                rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.2 (by omega), Fin.val_zero] at h2
                by_contra hc'
                rw [Nat.mod_eq_of_lt (by omega)] at h2
                omega
              rw [eZ, hr]
              have hset : Finset.univ.filter (fun j : Fin n => (j - q.s).val < n - 1) =
                  Finset.univ.erase (q.s - 1) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
                constructor
                · intro h hj; subst hj; omega
                · intro h
                  have hlt := (j - q.s).isLt
                  by_contra hc'
                  exact h (hrinj _ _ (by omega))
              rw [hset]
              have := Finset.add_sum_erase Finset.univ D (Finset.mem_univ (q.s - 1))
              change ∑ j ∈ Finset.univ.erase (q.s - 1), D j = _
              simp only [hD] at this ⊢
              rw [hD] at hsumD
              linarith
            have hinflow : ∀ v, inflow ⟨q.arcs, hloop⟩ (x b) v = d b v := by
              intro v
              obtain ⟨w, rfl⟩ := q.pi.surjective v
              rw [hin, eX]
              by_cases hw : w + 1 = q.s
              · rw [if_pos hw]
                have : w = q.s - 1 := eq_sub_of_add_eq hw
                subst this; rw [htot]; ring
              · rw [if_neg hw, htel w hw]; simp only [hD]; ring
            refine ⟨?_, hy0, ?_, ?_⟩
            · intro e he
              rw [ex]
              have h1 : ¬ e.2 = q.pi e.1 := by
                intro h; apply he; show e ∈ q.arcs
                unfold Quadruple.arcs; rw [Finset.mem_union]; left
                rw [Finset.mem_image]; exact ⟨e.1, Finset.mem_univ _, by rw [← h]⟩
              have h2 : ¬ (e.1 ≠ q.s ∧ e.2 = q.pi (e.1 - 1)) := by
                rintro ⟨h, h'⟩; apply he; show e ∈ q.arcs
                unfold Quadruple.arcs; rw [Finset.mem_union]; right
                rw [Finset.mem_image]; exact ⟨e.1, Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, by rw [← h']⟩
              rw [if_neg h1, if_neg h2]
            · intro i
              rw [hout, hinflow, ec, ed]
              by_cases hi : i = 0
              · subst hi; simp only [if_true]
                have : b * b ^ (n - 1) = b ^ n := by rw [← pow_succ']; congr 1; omega
                rw [← this]
              · simp only [hi, if_false]; field_simp; ring
            · intro i
              rw [hout, ec]
              by_cases hi : i = 0 <;> simp [hi, ha]
          have hnn : ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1),
              (0 ≤ ys b ∧ ys b ≤ b - b ^ (n - 1)) ∧ ∀ i, 0 ≤ X b i ∧ (i ≠ q.s → 0 ≤ Z b i) := by
            classical
            obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
            have hN3 : 3 ≤ N := by omega
            have hsLU : q.s ∉ q.L ∧ q.s ∉ q.U := by
              have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
              simpa using this
            have h0LU : (0 : Fin (N+2)) ∉ q.L ∧ (0 : Fin (N+2)) ∉ q.U := by
              have : (0 : Fin (N+2)) ∉ q.L ∪ q.U := by rw [q.partition]; simp
              simpa using this
            have hcls : ∀ v : Fin (N+2), v = 0 ∨ v = q.s ∨ v ∈ q.L ∨ v ∈ q.U := by
              intro v
              by_cases h0 : v = 0
              · exact Or.inl h0
              by_cases hs : v = q.s
              · exact Or.inr (Or.inl hs)
              have : v ∈ q.L ∪ q.U := by rw [q.partition]; simp [h0, hs]
              exact Or.inr (Or.inr (Finset.mem_union.1 this))
            have hLU : ∀ v, v ∈ q.L → v ∉ q.U := fun v h1 h2 => Finset.disjoint_left.1 q.disjoint h1 h2
            have hpis1 : q.pi (q.s - 1) = q.s := by
              have := (q.successor_iff (q.s - 1)).2 rfl; rwa [sub_add_cancel] at this
            have hcardpart : q.L.card + q.U.card = N := by
              have h := congrArg Finset.card q.partition
              rw [Finset.card_union_of_disjoint q.disjoint] at h
              have h1 : (Finset.univ \ {0, q.s} : Finset (Fin (N+2))).card = N + 2 - 2 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                  Finset.card_pair (Ne.symm q.s_ne_root)]
              omega
            -- Fin value helpers
            have valsub : ∀ a c : Fin (N+2), (a - c).val = if c.val ≤ a.val then a.val - c.val else a.val + (N+2) - c.val := by
              intro a c
              split_ifs with h
              · exact Fin.coe_sub_iff_le.2 (Fin.le_def.2 h)
              · rw [Fin.coe_sub_iff_lt.2 (Fin.lt_def.2 (by omega))]; omega
            have valadd : ∀ a c : Fin (N+2), (a + c).val = if a.val + c.val < N + 2 then a.val + c.val else a.val + c.val - (N+2) := by
              intro a c
              rw [Fin.val_add]
              split_ifs with h
              · exact Nat.mod_eq_of_lt h
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have val1 : (1 : Fin (N+2)).val = 1 := Fin.val_one _
            have hF : ∀ i : Fin (N+2), i ≠ q.s →
                Finset.univ.filter (fun j : Fin (N+2) => (j - q.s).val < (i - q.s).val) = insert q.s (I q (i - 1)) := by
              intro i hi
              ext j
              have hi' : i.val ≠ q.s.val := fun h => hi (Fin.ext h)
              have hjs : j = q.s ↔ j.val = q.s.val := Fin.ext_iff
              have hj1 : j = q.s - 1 ↔ j.val = (q.s - 1).val := Fin.ext_iff
              have hi1 : i - 1 = q.s ↔ (i - 1).val = q.s.val := Fin.ext_iff
              have hi2 : i - 1 = q.s - 1 ↔ (i - 1).val = (q.s - 1).val := Fin.ext_iff
              have VS : ∀ a c : Fin (N+2), (c.val ≤ a.val ∧ (a - c).val = a.val - c.val) ∨
                  (a.val < c.val ∧ (a - c).val = a.val + (N+2) - c.val) := by
                intro a c; rw [valsub]; split_ifs with h
                · exact Or.inl ⟨h, rfl⟩
                · exact Or.inr ⟨by omega, rfl⟩
              have VA : ∀ a c : Fin (N+2), (a.val + c.val < N + 2 ∧ (a + c).val = a.val + c.val) ∨
                  (N + 2 ≤ a.val + c.val ∧ (a + c).val = a.val + c.val - (N+2)) := by
                intro a c; rw [valadd]; split_ifs with h
                · exact Or.inl ⟨h, rfl⟩
                · exact Or.inr ⟨by omega, rfl⟩
              have e1 := VS j q.s
              have e2 := VS i q.s
              have e3 := VS q.s 1
              have e4 := VS i 1
              have e5 := VA q.s 1
              have e6 := VS j (q.s + 1)
              have e7 := VS (i - 1) (q.s + 1)
              rw [val1] at e3 e4 e5
              have := j.isLt; have := i.isLt; have := q.s.isLt
              have := (i - 1).isLt; have := (q.s + 1).isLt; have := (q.s - 1).isLt
              rw [Finset.mem_filter, Finset.mem_insert]
              simp only [Finset.mem_univ, true_and]
              unfold I
              split_ifs with hact
              · rw [Finset.mem_filter]
                simp only [active, rank, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_or] at hact ⊢
                rw [hjs, hj1]
                rw [hi1, hi2] at hact
                clear hjs hj1 hi1 hi2 hi VS VA valsub valadd
                generalize (j - q.s).val = A1 at *
                generalize (i - q.s).val = A2 at *
                generalize (j - (q.s + 1)).val = A6 at *
                generalize (i - 1 - (q.s + 1)).val = A7 at *
                generalize (q.s - 1).val = A3 at *
                generalize (i - 1).val = A4 at *
                generalize (q.s + 1).val = A5 at *
                generalize j.val = J at *
                generalize i.val = II at *
                generalize q.s.val = S at *
                omega
              · simp only [Finset.notMem_empty, or_false]
                simp only [active, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, not_or, not_and, not_not] at hact
                rw [hjs]
                rw [hi1, hi2] at hact
                clear hjs hj1 hi1 hi2 hi VS VA valsub valadd
                generalize (j - q.s).val = A1 at *
                generalize (i - q.s).val = A2 at *
                generalize (j - (q.s + 1)).val = A6 at *
                generalize (i - 1 - (q.s + 1)).val = A7 at *
                generalize (q.s - 1).val = A3 at *
                generalize (i - 1).val = A4 at *
                generalize (q.s + 1).val = A5 at *
                generalize j.val = J at *
                generalize i.val = II at *
                generalize q.s.val = S at *
                omega
            have e21 : N + 2 - 1 = N + 1 := by omega
            simp only [e21] at hys hy hc hd
            have hUL : ∀ v, v ∈ q.U → v ∉ q.L := fun v h2 h1 => hLU v h1 h2
            have hyU : ∀ b v, v ∈ q.U → y b v = b - b ^ (N+1) := by intro b v h; simp [hy, h]
            have hyL : ∀ b v, v ∈ q.L → y b v = 0 := by
              intro b v h; have : v ≠ q.s := fun e => hsLU.1 (e ▸ h)
              simp [hy, hLU v h, this]
            have hc0 : ∀ b, c b 0 = 1 := by intro b; simp [hc]
            have hcL : ∀ b v, v ∈ q.L → c b v = b ^ (N+1) := by
              intro b v h; have : v ≠ 0 := fun e => h0LU.1 (e ▸ h)
              simp [hc, this, hyL b v h]
            have hcU : ∀ b v, v ∈ q.U → c b v = b := by
              intro b v h; have : v ≠ 0 := fun e => h0LU.2 (e ▸ h)
              simp only [hc, this, if_false, hyU b v h]; ring
            have hcs : ∀ b, c b q.s = b ^ (N+1) + ys b := by
              intro b; simp [hc, hy, q.s_ne_root, hsLU.2]
            have hd0 : ∀ b, d b 0 = b ^ (N+1) := by intro b; simp [hd]
            have hdL : ∀ b v, 0 < b → v ∈ q.L → d b v = b ^ N := by
              intro b v hb h; have : v ≠ 0 := fun e => h0LU.1 (e ▸ h)
              have hb' := hb.ne'
              simp only [hd, this, if_false, hyL b v h, add_zero]
              field_simp; ring
            have hdU : ∀ b v, 0 < b → v ∈ q.U → d b v = 1 := by
              intro b v hb h; have : v ≠ 0 := fun e => h0LU.2 (e ▸ h)
              simp only [hd, this, if_false, hyU b v h]
              rw [show b ^ (N+1) + (b - b ^ (N+1)) = b by ring, div_self hb.ne']
            obtain ⟨G1, hG1d⟩ : ∃ G1 : ℝ → ℝ, G1 = fun b => ∑ m ∈ Finset.range (N+1), b ^ m := ⟨_, rfl⟩
            obtain ⟨G2, hG2d⟩ : ∃ G2 : ℝ → ℝ, G2 = fun b => ∑ m ∈ Finset.range N, b ^ m := ⟨_, rfl⟩
            obtain ⟨T, hTd⟩ : ∃ T : ℝ → ℝ, T = fun b => ∑ m ∈ Finset.range (N+1), ((N:ℝ) + 1 - m) * b ^ m := ⟨_, rfl⟩
            have hG1 : ∀ b, (1 - b) * G1 b = 1 - b ^ (N+1) := by
              intro b; rw [hG1d]; linear_combination -(geom_sum_mul b (N+1))
            have hG2 : ∀ b, (1 - b) * G2 b = 1 - b ^ N := by
              intro b; rw [hG2d]; linear_combination -(geom_sum_mul b N)
            have hTgen : ∀ b : ℝ, ∀ M : ℕ, (1 - b) * ∑ m ∈ Finset.range M, ((M:ℝ) - m) * b ^ m
                = M - ∑ k ∈ Finset.range M, b ^ (k+1) := by
              intro b M
              induction M with
              | zero => simp
              | succ M ih =>
                have h1 : ∑ m ∈ Finset.range (M+1), (((M+1:ℕ):ℝ) - m) * b ^ m
                    = ∑ m ∈ Finset.range M, ((M:ℝ) - m) * b ^ m + ∑ m ∈ Finset.range (M+1), b ^ m := by
                  rw [Finset.sum_range_succ, Finset.sum_range_succ (fun m => b ^ m)]
                  have : ∑ m ∈ Finset.range M, (((M+1:ℕ):ℝ) - m) * b ^ m
                      = ∑ m ∈ Finset.range M, ((M:ℝ) - m) * b ^ m + ∑ m ∈ Finset.range M, b ^ m := by
                    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _; push_cast; ring
                  rw [this]; push_cast; ring
                rw [h1, mul_add, ih, Finset.sum_range_succ (fun k => b ^ (k+1))]
                have := geom_sum_mul b (M+1)
                push_cast
                linear_combination -this
            have hT : ∀ b, (1 - b) * T b = (N + 1) - ∑ k ∈ Finset.range (N+1), b ^ (k+1) := by
              intro b
              have := hTgen b (N+1)
              rw [hTd]; push_cast at this; simpa using this
            have hT1gen : ∀ M : ℕ, ∑ m ∈ Finset.range M, ((M:ℝ) - m) = M * (M + 1) / 2 := by
              intro M
              induction M with
              | zero => simp
              | succ M ih =>
                rw [Finset.sum_range_succ]
                have : ∑ m ∈ Finset.range M, (((M+1:ℕ):ℝ) - m) = ∑ m ∈ Finset.range M, ((M:ℝ) - m) + M := by
                  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  push_cast; ring
                rw [this, ih]; push_cast; ring
            have hT1 : T 1 = ((N:ℝ) + 1) * (N + 2) / 2 := by
              have := hT1gen (N+1)
              rw [hTd]; push_cast at this; simp only [one_pow, mul_one]
              rw [this]; ring
            obtain ⟨α, hαd⟩ : ∃ α : Fin (N+2) → ℤ, α = fun j => if j ∈ q.U then 1 else 0 := ⟨_, rfl⟩
            obtain ⟨β, hβd⟩ : ∃ β : Fin (N+2) → ℤ, β = fun j => if q.pi j ∈ q.L then -1 else 0 := ⟨_, rfl⟩
            obtain ⟨γ, hγd⟩ : ∃ γ : Fin (N+2) → ℤ, γ = fun j =>
                (if j ∈ q.L ∧ q.pi j ≠ 0 then 1 else 0) - (if j ∈ q.U ∧ q.pi j = 0 then 1 else 0) := ⟨_, rfl⟩
            have hact : ∀ j ∈ active q, j ≠ q.s ∧ q.pi j ≠ q.s := by
              intro j hj
              have hj' : j ≠ q.s ∧ j ≠ q.s - 1 := by simpa [active] using hj
              exact ⟨hj'.1, fun h => hj'.2 (q.pi.injective (h.trans hpis1.symm))⟩
            have hPj : ∀ b, 0 < b → ∀ j ∈ active q, d b (q.pi j) - c b j
                = (1 - b) * ((α j : ℝ) + β j * G2 b + γ j * G1 b) := by
              intro b hb j hj
              obtain ⟨hjs, hpj⟩ := hact j hj
              have hfp := q.fixedPointFree j
              have key : (1 - b) * ((α j : ℝ) + β j * G2 b + γ j * G1 b)
                  = (1 - b) * α j + β j * ((1 - b) * G2 b) + γ j * ((1 - b) * G1 b) := by ring
              rw [key, hG1 b, hG2 b, hαd, hβd, hγd]
              rcases hcls j with h1|h1|h1|h1 <;> rcases hcls (q.pi j) with h2|h2|h2|h2
              all_goals first
                | exact absurd h1 hjs
                | exact absurd h2 hpj
                | exact absurd (h2.trans h1.symm) hfp
                | skip
              all_goals first
                | (rw [h2, hd0 b])
                | (rw [hdL b _ hb h2])
                | (rw [hdU b _ hb h2])
              all_goals first
                | (subst h1; rw [hc0 b])
                | (rw [hcL b _ h1])
                | (rw [hcU b _ h1])
              all_goals (try (have h3 : q.pi j ≠ 0 := by intro e; simp [e, h0LU] at h2))
              all_goals (try (have h4 : j ≠ 0 := by intro e; simp [e, h0LU] at h1))
              all_goals simp [h0LU, hLU, hUL, *]
              all_goals ring
            have hA1 : ∀ j ∈ active q, alpha1 q j = α j + β j * N + γ j * (N + 1) := by
              intro j hj
              obtain ⟨hjs, hpj⟩ := hact j hj
              have hfp := q.fixedPointFree j
              rw [hαd, hβd, hγd]
              unfold alpha1 W R
              rcases hcls (q.pi j) with h2|h2|h2|h2 <;> rcases hcls j with rfl|h1|h1|h1
              all_goals first
                | exact absurd h2 hfp
                | exact absurd h1 hjs
                | exact absurd h2 hpj
                | exact absurd (h2.trans h1.symm) hfp
                | skip
              all_goals (try (have h3 : q.pi j ≠ 0 := by intro e; simp [e, h0LU] at h2))
              all_goals (try (have h4 : j ≠ 0 := by intro e; simp [e, h0LU] at h1))
              all_goals simp [Finset.mem_filter, hj, hLU, hUL, *]
              all_goals (push_cast; ring)
            have hcpR : (q.L.card : ℝ) + q.U.card = N := by exact_mod_cast hcardpart
            have hDs : ∀ b, 0 < b → d b (q.pi q.s) - c b q.s
                = (1 - b) * (T b - q.L.card * G1 b - q.U.card) := by
              intro b hb
              rw [hdU b _ hb hpis, hcs b, hys]
              simp only
              linear_combination hcpR - hT b + (q.L.card : ℝ) * hG1 b
            have hIact : ∀ i, ∀ j ∈ I q i, j ∈ active q := by
              intro i j hj
              unfold I at hj
              split_ifs at hj
              · exact (Finset.mem_filter.1 hj).1
              · simp at hj
            obtain ⟨SA, hSA⟩ : ∃ SA : Fin (N+2) → ℤ, SA = fun i => ∑ j ∈ I q (i - 1), α j := ⟨_, rfl⟩
            obtain ⟨SB, hSB⟩ : ∃ SB : Fin (N+2) → ℤ, SB = fun i => ∑ j ∈ I q (i - 1), β j := ⟨_, rfl⟩
            obtain ⟨SG, hSG⟩ : ∃ SG : Fin (N+2) → ℤ, SG = fun i => ∑ j ∈ I q (i - 1), γ j := ⟨_, rfl⟩
            obtain ⟨Qe, hQed⟩ : ∃ Qe : ℝ → ℝ → ℝ → ℝ → ℝ,
                Qe = fun A B Γ b => T b + Γ * G1 b + B * G2 b + A := ⟨_, rfl⟩
            have hZf : ∀ b, 0 < b → ∀ i, i ≠ q.s →
                Z b i = (1 - b) * Qe ((SA i : ℝ) - q.U.card) (SB i) ((SG i : ℝ) - q.L.card) b := by
              intro b hb i hi
              have hsnot : q.s ∉ I q (i - 1) := fun h => (hact _ (hIact _ _ h)).1 rfl
              rw [hZ]
              simp only
              rw [hF i hi, Finset.sum_insert hsnot, hDs b hb,
                Finset.sum_congr rfl (fun j hj => hPj b hb j (hIact _ j hj)), ← Finset.mul_sum,
                Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hQed, hSA, hSB, hSG]
              push_cast
              ring
            have hZs : ∀ b, Z b q.s = 0 := by
              intro b; rw [hZ]
              apply Finset.sum_eq_zero
              intro j hj
              have h := (Finset.mem_filter.1 hj).2
              rw [sub_self, Fin.val_zero] at h
              omega
            -- integer bounds
            have hSAb : ∀ i, 0 ≤ SA i ∧ SA i ≤ q.U.card := by
              intro i
              rw [hSA, hαd]; simp only
              rw [Finset.sum_boole]
              refine ⟨Nat.cast_nonneg _, ?_⟩
              exact_mod_cast Finset.card_le_card (fun j hj => (Finset.mem_filter.1 hj).2)
            have hSBb : ∀ i, -(q.L.card : ℤ) ≤ SB i ∧ SB i ≤ 0 := by
              intro i
              rw [hSB, hβd]; simp only
              have : ∀ j, (if q.pi j ∈ q.L then (-1:ℤ) else 0) = -(if q.pi j ∈ q.L then 1 else 0) := by
                intro j; split_ifs <;> simp
              rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_neg_distrib, Finset.sum_boole]
              have hc : ((I q (i-1)).filter (fun j => q.pi j ∈ q.L)).card ≤ q.L.card :=
                Finset.card_le_card_of_injOn q.pi (fun j hj => (Finset.mem_filter.1 hj).2)
                  (fun a _ b _ h => q.pi.injective h)
              constructor
              · have : (((I q (i-1)).filter (fun j => q.pi j ∈ q.L)).card : ℤ) ≤ q.L.card := by exact_mod_cast hc
                linarith
              · simp
            have hSGb : ∀ i, -1 ≤ SG i ∧ SG i ≤ q.L.card := by
              intro i
              rw [hSG, hγd]; simp only
              rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
              have hc1 : ((I q (i-1)).filter (fun j => j ∈ q.L ∧ q.pi j ≠ 0)).card ≤ q.L.card :=
                Finset.card_le_card (fun j hj => (Finset.mem_filter.1 hj).2.1)
              have hc2 : ((I q (i-1)).filter (fun j => j ∈ q.U ∧ q.pi j = 0)).card ≤ ({0} : Finset (Fin (N+2))).card :=
                Finset.card_le_card_of_injOn q.pi (fun j hj => by simp [(Finset.mem_filter.1 hj).2.2])
                  (fun a _ b _ h => q.pi.injective h)
              rw [Finset.card_singleton] at hc2
              have h1 : (((I q (i-1)).filter (fun j => j ∈ q.L ∧ q.pi j ≠ 0)).card : ℤ) ≤ q.L.card := by exact_mod_cast hc1
              have h2 : (((I q (i-1)).filter (fun j => j ∈ q.U ∧ q.pi j = 0)).card : ℤ) ≤ 1 := by exact_mod_cast hc2
              constructor <;> push_cast <;> omega
            -- the first-order value
            have hVal : ∀ i, i ≠ q.s → 0 ≤ alphaS (N+2) + SA i + SB i * N + SG i * (N + 1) := by
              intro i hi
              have hsum' : 0 ≤ alphaS (N+2) + ∑ j ∈ I q (i - 1), alpha1 q j := by
                by_cases ha : i - 1 ∈ active q
                · exact hsum _ ha
                · have : I q (i - 1) = ∅ := by unfold I; simp [ha]
                  rw [this, Finset.sum_empty, add_zero]
                  unfold alphaS; split_ifs <;> positivity
              rw [Finset.sum_congr rfl (fun j hj => hA1 j (hIact _ j hj)), Finset.sum_add_distrib,
                Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum'
              rw [hSA, hSB, hSG]; simp only
              linarith
            obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ → ℝ → ℕ → ℝ, w = fun A B Γ m =>
                ((N:ℝ) + 1 - m) + Γ + (if m < N then B else 0) + (if m = 0 then A else 0) := ⟨_, rfl⟩
            have hcoef : ∀ A B Γ b, Qe A B Γ b = ∑ m ∈ Finset.range (N+1), w A B Γ m * b ^ m := by
              intro A B Γ b
              have h3 : ∑ m ∈ Finset.range (N+1), (if m < N then B else 0) * b ^ m = B * G2 b := by
                rw [Finset.sum_range_succ, hG2d, Finset.mul_sum]
                simp only [lt_irrefl, if_false, zero_mul, add_zero]
                apply Finset.sum_congr rfl; intro m hm; rw [if_pos (Finset.mem_range.1 hm)]
              have h4 : ∑ m ∈ Finset.range (N+1), (if m = 0 then A else 0) * b ^ m = A := by
                rw [Finset.sum_eq_single 0]
                · simp
                · intro m _ hm; simp [hm]
                · intro h; simp at h
              have h1 : ∑ m ∈ Finset.range (N+1), ((N:ℝ) + 1 - m) * b ^ m = T b := by rw [hTd]
              have h2 : ∑ m ∈ Finset.range (N+1), Γ * b ^ m = Γ * G1 b := by rw [hG1d, Finset.mul_sum]
              rw [hQed, hw]
              simp only [add_mul, Finset.sum_add_distrib]
              rw [h1, h2, h3, h4]
            have hQe1 : ∀ A B Γ, Qe A B Γ 1 = ((N:ℝ) + 1) * (N + 2) / 2 + Γ * (N + 1) + B * N + A := by
              intro A B Γ
              rw [hQed]; simp only
              rw [hT1, hG1d, hG2d]; simp
            have hQc : ∀ A B Γ, Continuous (fun b => Qe A B Γ b) := by
              intro A B Γ
              rw [hQed, hTd, hG1d, hG2d]
              fun_prop
            have hEv : ∀ f : ℝ → ℝ, Continuous f → 0 < f 1 →
                ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < f b := by
              intro f hf h1
              exact Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hf.tendsto 1).eventually (lt_mem_nhds h1))
            have E1 : ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < b ∧ b < 1 := by
              have h : ∀ᶠ b in nhds (1:ℝ), 0 < b := lt_mem_nhds one_pos
              exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds h).and self_mem_nhdsWithin
            have hSC : ∀ (M : ℕ) (w : ℕ → ℝ) (b : ℝ), 0 < b → b ≤ 1 →
                (∀ m < N + 1, (m < M → 0 ≤ w m) ∧ (M ≤ m → w m ≤ 0)) →
                b ^ M * ∑ m ∈ Finset.range (N+1), w m ≤ ∑ m ∈ Finset.range (N+1), w m * b ^ m := by
              intro M w b hb0 hb1 hw
              rw [Finset.mul_sum]
              apply Finset.sum_le_sum
              intro m hm
              rw [Finset.mem_range] at hm
              rcases lt_or_ge m M with h | h
              · have := (hw m hm).1 h
                have : b ^ M ≤ b ^ m := pow_le_pow_of_le_one hb0.le hb1 h.le
                nlinarith
              · have := (hw m hm).2 h
                have : b ^ m ≤ b ^ M := pow_le_pow_of_le_one hb0.le hb1 h
                nlinarith
            -- tie handling: if the coefficients cross once and sum to zero, nonneg eventually
            have hTie : ∀ A B Γ (M : ℕ), Qe A B Γ 1 = 0 →
                (∀ m < N + 1, (m < M → 0 ≤ w A B Γ m) ∧ (M ≤ m → w A B Γ m ≤ 0)) →
                ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), 0 ≤ Qe A B Γ b := by
              intro A B Γ M h0 hcr
              filter_upwards [E1] with b hb
              have hs := hSC M (w A B Γ) b hb.1 hb.2.le hcr
              have hs1 : ∑ m ∈ Finset.range (N+1), w A B Γ m = 0 := by
                have := hcoef A B Γ 1; simp only [one_pow, mul_one] at this; rw [← this, h0]
              rw [hs1, mul_zero, ← hcoef] at hs
              exact hs
            have hNonneg : ∀ A B Γ, (0 < Qe A B Γ 1 ∨ (Qe A B Γ 1 = 0 ∧ ∃ M : ℕ,
                ∀ m < N + 1, (m < M → 0 ≤ w A B Γ m) ∧ (M ≤ m → w A B Γ m ≤ 0))) →
                ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), 0 ≤ Qe A B Γ b := by
              intro A B Γ h
              rcases h with h | ⟨h0, M, hM⟩
              · filter_upwards [hEv _ (hQc A B Γ) h] with b hb using hb.le
              · exact hTie A B Γ M h0 hM
            have hParity : (∃ K : ℕ, N = 2 * K ∧ q.L.card = K ∧ q.U.card = K ∧ alphaS (N+2) = (K:ℤ) + 1) ∨
                (∃ K : ℕ, N = 2 * K + 1 ∧ q.L.card = K + 1 ∧ q.U.card = K ∧ alphaS (N+2) = 1) := by
              have hu := hcards.1
              have hl := hcards.2
              rcases Nat.even_or_odd N with ⟨K, hK⟩ | ⟨K, hK⟩
              · left
                refine ⟨K, by omega, by rw [hl]; omega, by rw [hu]; omega, ?_⟩
                unfold alphaS
                rw [if_pos ⟨K + 1, by omega⟩, show (N + 2) / 2 = K + 1 by omega]
                push_cast; ring
              · right
                refine ⟨K, by omega, by rw [hl]; omega, by rw [hu]; omega, ?_⟩
                unfold alphaS
                rw [if_neg (Nat.not_even_iff_odd.2 ⟨K + 1, by omega⟩)]
            have hαS : ((alphaS (N+2) : ℤ) : ℝ) = ((N:ℝ) + 1) * (N + 2) / 2 - (q.L.card : ℝ) * (N + 1) - q.U.card := by
              rcases hParity with ⟨K, hK, hl, hu, ha⟩ | ⟨K, hK, hl, hu, ha⟩
              · rw [ha, hl, hu, hK]; push_cast; ring
              · rw [ha, hl, hu, hK]; push_cast; ring
            have hwm : ∀ A B Γ (m : ℕ), m < N + 1 →
                (m = 0 ∧ w A B Γ m = N + 1 + Γ + B + A) ∨ (0 < m ∧ m < N ∧ w A B Γ m = N + 1 - m + Γ + B) ∨
                (m = N ∧ w A B Γ m = 1 + Γ) := by
              intro A B Γ m hm
              rw [hw]; simp only
              rcases (by omega : m = 0 ∨ (0 < m ∧ m < N) ∨ m = N) with h | ⟨h1, h2⟩ | h
              · subst h; left; refine ⟨rfl, ?_⟩; rw [if_pos (by omega), if_pos rfl]; push_cast; ring
              · right; left; refine ⟨h1, h2, ?_⟩; rw [if_pos h2, if_neg (by omega)]; ring
              · right; right; subst h; refine ⟨rfl, ?_⟩; rw [if_neg (lt_irrefl _), if_neg (by omega)]; ring
            have E4 : ∀ i, ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), i ≠ q.s →
                0 ≤ Qe ((SA i : ℝ) - q.U.card) (SB i) ((SG i : ℝ) - q.L.card) b := by
              intro i
              by_cases hi : i = q.s
              · exact Filter.Eventually.of_forall (fun b h => absurd hi h)
              refine (hNonneg _ _ _ ?_).mono (fun b hb _ => hb)
              have hv := hVal i hi
              have hQv : Qe ((SA i : ℝ) - q.U.card) (SB i) ((SG i : ℝ) - q.L.card) 1
                  = ((alphaS (N+2) + SA i + SB i * N + SG i * (N + 1) : ℤ) : ℝ) := by
                rw [hQe1]; push_cast; rw [hαS]; ring
              rcases hv.lt_or_eq with hpos | hzero
              · left; rw [hQv]; exact_mod_cast hpos
              right
              refine ⟨by rw [hQv, ← hzero]; simp, ?_⟩
              obtain ⟨hA0, hA1'⟩ := hSAb i
              obtain ⟨hB0, hB1⟩ := hSBb i
              obtain ⟨hG0, hG1'⟩ := hSGb i
              rcases hParity with ⟨K, hK, hl, hu, ha⟩ | ⟨K, hK, hl, hu, ha⟩
              · -- even
                rw [ha, hK] at hzero
                rw [hl] at hB0 hG1'
                rw [hu] at hA1'
                have hK2 : 2 ≤ K := by omega
                have key : (2 * (K:ℤ) + 1) * (SG i + SB i + 1) = K + SB i - SA i := by
                  push_cast at hzero; linear_combination -hzero
                have ht : SG i + SB i + 1 = 0 := by
                  rcases lt_trichotomy (SG i + SB i + 1) 0 with h | h | h
                  · have := mul_le_mul_of_nonneg_left (show SG i + SB i + 1 ≤ -1 by omega)
                      (show (0:ℤ) ≤ 2 * K + 1 by positivity)
                    linarith
                  · exact h
                  · have := mul_le_mul_of_nonneg_left (show 1 ≤ SG i + SB i + 1 by omega)
                      (show (0:ℤ) ≤ 2 * K + 1 by positivity)
                    linarith
                rw [ht, mul_zero] at key
                have hSAr : (SA i : ℝ) = K + SB i := by
                  have : SA i = K + SB i := by linarith
                  exact_mod_cast this
                have hSGr : (SG i : ℝ) = -1 - SB i := by
                  have : SG i = -1 - SB i := by linarith
                  exact_mod_cast this
                have hBr : -(K:ℝ) ≤ SB i := by exact_mod_cast hB0
                have hBr' : (SB i : ℝ) ≤ 0 := by exact_mod_cast hB1
                refine ⟨K, fun m hm => ?_⟩
                rw [hl, hu, hSAr, hSGr]
                have hKN : (N:ℝ) = 2 * K := by exact_mod_cast hK
                rcases hwm _ _ _ m hm with ⟨h0, hwv⟩ | ⟨h1, h2, hwv⟩ | ⟨h0, hwv⟩
                · rw [hwv, hKN]; subst h0
                  exact ⟨fun _ => by linarith, fun h => absurd h (by omega)⟩
                · rw [hwv, hKN]
                  constructor
                  · intro hmK; have : (m:ℝ) < K := by exact_mod_cast hmK
                    linarith
                  · intro hmK; have : (K:ℝ) ≤ m := by exact_mod_cast hmK
                    linarith
                · rw [hwv]
                  exact ⟨fun h => absurd h (by omega), fun _ => by linarith⟩
              · -- odd
                rw [ha, hK] at hzero
                rw [hl] at hB0 hG1'
                rw [hu] at hA1'
                have hK1 : 1 ≤ K := by omega
                have key : (2 * (K:ℤ) + 2) * (SG i + SB i) = -(1 + SA i - SB i) := by
                  push_cast at hzero; linear_combination -hzero
                have ht : SG i + SB i = -1 := by
                  rcases lt_trichotomy (SG i + SB i) (-1) with h | h | h
                  · have := mul_le_mul_of_nonneg_left (show SG i + SB i ≤ -2 by omega)
                      (show (0:ℤ) ≤ 2 * K + 2 by positivity)
                    push_cast at hB0 hA1'
                    linarith
                  · exact h
                  · have := mul_le_mul_of_nonneg_left (show 0 ≤ SG i + SB i by omega)
                      (show (0:ℤ) ≤ 2 * K + 2 by positivity)
                    linarith
                rw [ht] at key
                push_cast at hB0 hA1'
                have hSAr : (SA i : ℝ) = K := by
                  have : SA i = K := by linarith
                  exact_mod_cast this
                have hSBr : (SB i : ℝ) = -(K:ℝ) - 1 := by
                  have : SB i = -K - 1 := by linarith
                  exact_mod_cast this
                have hSGr : (SG i : ℝ) = K := by
                  have : SG i = K := by linarith
                  exact_mod_cast this
                refine ⟨K, fun m hm => ?_⟩
                rw [hl, hu, hSAr, hSGr, hSBr]
                have hKN : (N:ℝ) = 2 * K + 1 := by exact_mod_cast hK
                rcases hwm _ _ _ m hm with ⟨h0, hwv⟩ | ⟨h1, h2, hwv⟩ | ⟨h0, hwv⟩
                · rw [hwv, hKN]; subst h0
                  push_cast
                  exact ⟨fun _ => by linarith, fun h => absurd h (by omega)⟩
                · rw [hwv, hKN]
                  push_cast
                  constructor
                  · intro hmK; have : (m:ℝ) < K := by exact_mod_cast hmK
                    linarith
                  · intro hmK; have : (K:ℝ) ≤ m := by exact_mod_cast hmK
                    linarith
                · rw [hwv]
                  push_cast
                  exact ⟨fun _ => by linarith, fun _ => by linarith⟩
            have hysF : ∀ b, ys b = (1 - b) * (G1 b - (T b - (q.L.card : ℝ) * G1 b - q.U.card)) := by
              intro b
              have e1 := hG1 b
              have e2 := hT b
              rw [hys]; simp only
              linear_combination -hcpR - (1 + (q.L.card : ℝ)) * e1 + e2
            have hys2 : ∀ b, b - b ^ (N+1) - ys b = (1 - b) * Qe (-(q.U.card : ℝ) - 1) 0 (-(q.L.card : ℝ)) b := by
              intro b
              have e1 := hG1 b
              have e2 := hT b
              rw [hys, hQed]; simp only
              linear_combination hcpR - e2 + (q.L.card : ℝ) * e1
            have E2 : ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < G1 b - (T b - (q.L.card : ℝ) * G1 b - q.U.card) := by
              apply hEv
              · rw [hTd, hG1d]; fun_prop
              · have hG11 : G1 1 = N + 1 := by rw [hG1d]; simp
                rw [hG11, hT1]
                rcases hParity with ⟨K, hK, hl, hu, ha⟩ | ⟨K, hK, hl, hu, ha⟩
                · rw [hl, hu]
                  have hKN : (N:ℝ) = 2 * K := by exact_mod_cast hK
                  have hK2 : (2:ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
                  rw [hKN]; nlinarith
                · rw [hl, hu]
                  have hKN : (N:ℝ) = 2 * K + 1 := by exact_mod_cast hK
                  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
                  rw [hKN]; push_cast; nlinarith
            have E3 : ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), 0 ≤ Qe (-(q.U.card : ℝ) - 1) 0 (-(q.L.card : ℝ)) b := by
              apply hNonneg
              rw [hQe1]
              rcases hParity with ⟨K, hK, hl, hu, ha⟩ | ⟨K, hK, hl, hu, ha⟩
              · left
                rw [hl, hu]
                have hKN : (N:ℝ) = 2 * K := by exact_mod_cast hK
                have hK2 : (2:ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
                rw [hKN]; nlinarith
              · right
                rw [hl, hu]
                have hKN : (N:ℝ) = 2 * K + 1 := by exact_mod_cast hK
                refine ⟨by rw [hKN]; push_cast; ring, K + 1, fun m hm => ?_⟩
                rcases hwm _ _ _ m hm with ⟨h0, hwv⟩ | ⟨h1, h2, hwv⟩ | ⟨h0, hwv⟩
                · rw [hwv, hKN]; subst h0; push_cast
                  exact ⟨fun _ => by linarith, fun _ => by linarith⟩
                · rw [hwv, hKN]
                  push_cast
                  constructor
                  · intro hmK; have : (m:ℝ) < K + 1 := by exact_mod_cast hmK
                    linarith
                  · intro hmK; have : (K:ℝ) + 1 ≤ m := by exact_mod_cast hmK
                    linarith
                · rw [hwv]; push_cast
                  exact ⟨fun h => absurd h (by omega), fun _ => by linarith⟩
            have E5 : ∀ i, ∀ᶠ b in nhdsWithin (1:ℝ) (Set.Iio 1), i ≠ q.s →
                0 < b ^ (N+1) - (1 - b) * Qe ((SA i : ℝ) - q.U.card) (SB i) ((SG i : ℝ) - q.L.card) b := by
              intro i
              refine (hEv _ ?_ ?_).mono (fun b hb _ => hb)
              · exact (continuous_pow _).sub ((continuous_const.sub continuous_id).mul (hQc _ _ _))
              · simp
            simp only [e21]
            filter_upwards [E1, E2, E3, Filter.eventually_all.2 E4, Filter.eventually_all.2 E5]
              with b hb h2 h3 h4 h5
            have h1b : 0 ≤ 1 - b := by linarith [hb.2]
            have hys0 : 0 ≤ ys b := by rw [hysF b]; exact mul_nonneg h1b h2.le
            have hys1 : ys b ≤ b - b ^ (N+1) := by
              have := hys2 b
              have := mul_nonneg h1b h3
              linarith
            refine ⟨⟨hys0, hys1⟩, fun i => ?_⟩
            have hpow := pow_pos hb.1 (N+1)
            by_cases hi : i = q.s
            · subst hi
              rw [hX]; simp only
              rw [hZs, hcs]
              exact ⟨by linarith, fun h => absurd rfl h⟩
            · have hz := hZf b hb.1 i hi
              have hq := h4 i hi
              have hx := h5 i hi
              have hci : b ^ (N+1) ≤ c b i := by
                rcases hcls i with h | h | h | h
                · rw [h, hc0]; exact pow_le_one₀ hb.1.le hb.2.le
                · exact absurd h hi
                · rw [hcL b i h]
                · rw [hcU b i h]
                  have := pow_le_pow_of_le_one hb.1.le hb.2.le (show 1 ≤ N + 1 by omega)
                  simpa using this
              constructor
              · rw [hX]; simp only
                rw [hz]; linarith
              · intro _; rw [hz]; exact mul_nonneg h1b hq
          refine ⟨⟨q.arcs, hloop⟩, subset_rfl, ?_⟩
          have hev : ∀ᶠ b : ℝ in nhdsWithin (1:ℝ) (Set.Iio 1), 0 < b :=
            eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1:ℝ) ∈ Set.Ioi 0))
          have hev1 : ∀ᶠ b : ℝ in nhdsWithin (1:ℝ) (Set.Iio 1), b < 1 := self_mem_nhdsWithin
          filter_upwards [hnn, hev, hev1] with b hb hb0 hb1
          obtain ⟨⟨hys0, hys1⟩, hXZ⟩ := hb
          have hab : b ^ (n - 1) ≤ b := by
            have := pow_le_pow_of_le_one hb0.le hb1.le (by omega : 1 ≤ n - 1)
            simpa using this
          have hsU : q.s ∉ q.U := by
            have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
            simp at this; exact this.2
          have hsL : q.s ∉ q.L := by
            have : q.s ∉ q.L ∪ q.U := by rw [q.partition]; simp
            simp at this; exact this.1
          refine ⟨hb0, hb1, x b, y b, ⟨hshape _ subset_rfl, hind b hb0 hb1, hcore b hb0 hb1, ?_, ?_, ?_⟩,
            ⟨hcore b hb0 hb1, ?_, ?_⟩⟩
          · intro e he
            show x b e = 0
            rw [hx]
            dsimp only
            have h1 : ¬ e.2 = q.pi e.1 := by
              intro h; apply he; simp only [Quadruple.basis, Quadruple.arcs, Finset.mem_union, Finset.mem_image,
                Finset.mem_univ, true_and]
              left; exact ⟨e.1, by rw [← h]⟩
            have h2 : ¬ (e.1 ≠ q.s ∧ e.2 = q.pi (e.1 - 1)) := by
              rintro ⟨h, h'⟩; apply he; simp only [Quadruple.basis, Quadruple.arcs, Finset.mem_union, Finset.mem_image,
                Finset.mem_univ, true_and, Finset.mem_erase]
              right; exact ⟨e.1, ⟨h, trivial⟩, by rw [← h']⟩
            rw [if_neg h1, if_neg h2]
          · intro i hi
            show y b i = 0
            have hiU : i ∉ q.U := Finset.disjoint_left.1 q.disjoint hi
            have his : i ≠ q.s := fun h => hsL (h ▸ hi)
            rw [hy]; simp [hiU, his]
          · intro i hi
            show y b i = b - b ^ (n - 1)
            have hi' : i ∈ q.U := hi
            rw [hy]; simp [hi']
          · intro e he
            have he' : e ∈ q.arcs := he
            rw [hx]; dsimp only
            split_ifs with h1 h2
            · exact (hXZ _).1
            · exact (hXZ _).2 h2.1
            · exact le_rfl
          · intro i hi0
            rw [hy]; dsimp only
            split_ifs with h1 h2
            · constructor <;> linarith
            · exact ⟨hys0, hys1⟩
            · constructor <;> linarith)
