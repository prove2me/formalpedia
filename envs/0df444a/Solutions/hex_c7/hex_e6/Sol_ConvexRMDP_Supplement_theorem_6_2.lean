-- Prove2me | solution 1 for ConvexRMDP.Supplement.theorem_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:00:56.202669+00:00
-- url     : https://prove2.me/submissions/2070d905-342f-4e32-9bb0-32fe269b56ee

import Mathlib
import Definitions.hex_e4.hex_8b.Def_ConvexRMDP_Supplement_Assumption61
import Definitions.hex_7d.hex_d1.Def_ConvexRMDP_Supplement_feasible64

open ConvexRMDP
open ConvexRMDP.Supplement

/-- **Theorem 6.2 (corrected: min over s′ inside each action term; Slater point feasible)**
(Grand-Clément & Petrik, arXiv:2209.10187v2, p.21). Under Assumption 6.1, the set of optimal solutions
to the convex program (6.3), `max {∑_s x_s | 1 ≤ x_s ≤ t̃(x)_s, ∀ s}` with `t̃` of (6.2), coincides with
the set of optimal solutions to the convex program (6.4).

**Formalization Note.** (6.4) is `feasible64` with objective `∑_s x_s`, stated with the minimum over
`s'` inside each action term through the epigraph variable `w_{sa}` (the printed program puts it
outside the sum over actions; see `feasible64`), and Assumption 6.1 is `Assumption61` with the
corrected Slater condition. "The optimal solutions coincide" is: the `x`-components of the optimal
solutions of (6.4) are exactly the optimal solutions of (6.3). "Convex program" (§1.1, p.4: a concave
objective maximized over a closed convex set) is the last two clauses: the feasible set of (6.4), in all
its variables, is convex ("The concavity of (6.4) can be proved exactly as the concavity of (5.10)",
p.21) and closed (the objective is linear). `A` is nonempty and `b > 0`, as required by the uniform
weights. -/
theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : SRMDP S A) (b : ℝ) (hb : 0 < b) (m : ℕ) (g : S → Fin m → (A → S → ℝ) → ℝ)
    (hg : Assumption61 M m g) :
    Prod.fst '' {v | v ∈ feasible64 M b m g ∧
        ∀ v' ∈ feasible64 M b m g, ∑ s, v'.1 s ≤ ∑ s, v.1 s} =
      {x : S → ℝ | (∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s) ∧
        ∀ x' : S → ℝ, (∀ s, 1 ≤ x' s ∧ x' s ≤ M.tOp b x' s) → ∑ s, x' s ≤ ∑ s, x s} ∧
    Convex ℝ (feasible64 M b m g) ∧ IsClosed (feasible64 M b m g) := by
      have hCC : Convex ℝ (feasible64 M b m g) ∧ IsClosed (feasible64 M b m g) := by
        have hP : ∀ (G0 : (A × S → ℝ) → ℝ) (ξ0 : ℝ) (y0 : A × S → ℝ), 0 ≤ ξ0 →
            (∀ p, ((∑ j, y0 j * p j - ξ0 * G0 p : ℝ) : EReal) ≤
              persp (conj (fun q => ((G0 q : ℝ) : EReal))) ξ0 y0) ∧
            (∀ c : ℝ, (∀ p, ∑ j, y0 j * p j - ξ0 * G0 p ≤ c) →
              persp (conj (fun q => ((G0 q : ℝ) : EReal))) ξ0 y0 ≤ (c : EReal)) := by
          intro G0 ξ0 y0 hξ
          rcases hξ.lt_or_eq with hξ | hξ
          · simp only [persp, if_pos hξ]
            constructor
            · intro p
              have h1 : ((∑ j, y0 j * p j - ξ0 * G0 p : ℝ) : EReal) =
                  (ξ0 : EReal) * ((∑ j, (ξ0⁻¹ • y0) j * p j - G0 p : ℝ) : EReal) := by
                rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
                simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
                rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hξ.ne', one_mul]
              rw [h1]
              apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hξ.le)
              unfold conj
              exact le_iSup_of_le p (by rw [EReal.coe_sub])
            · intro c hc
              have h2 : conj (fun q => ((G0 q : ℝ) : EReal)) (ξ0⁻¹ • y0) ≤ ((c / ξ0 : ℝ) : EReal) := by
                unfold conj
                refine iSup_le fun p => ?_
                rw [← EReal.coe_sub]
                refine EReal.coe_le_coe_iff.2 ?_
                have := hc p
                rw [le_div_iff₀ hξ]
                simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
                have e : (ξ0⁻¹ * ∑ j, y0 j * p j - G0 p) * ξ0 = ∑ j, y0 j * p j - ξ0 * G0 p := by
                  rw [sub_mul, mul_right_comm, inv_mul_cancel₀ hξ.ne', one_mul, mul_comm (G0 p)]
                rw [e]; exact this
              calc (ξ0 : EReal) * conj (fun q => ((G0 q : ℝ) : EReal)) (ξ0⁻¹ • y0)
                  ≤ (ξ0 : EReal) * ((c / ξ0 : ℝ) : EReal) :=
                    mul_le_mul_of_nonneg_left h2 (by exact_mod_cast hξ.le)
                _ = c := by rw [← EReal.coe_mul, mul_div_assoc', mul_div_cancel_left₀ _ hξ.ne']
          · subst hξ
            simp only [persp, lt_irrefl, if_false, zero_mul, sub_zero]
            constructor
            · intro p
              have hp : p ∈ AubinLipschitz.effDom (conj (conj (fun q => ((G0 q : ℝ) : EReal)))) := by
                show _ ≠ ⊤
                refine ne_top_of_le_ne_top (b := ((G0 p : ℝ) : EReal)) (EReal.coe_ne_top _) ?_
                unfold conj
                refine iSup_le fun q => ?_
                have : ((∑ j, q j * p j - G0 p : ℝ) : EReal) ≤
                    ⨆ p', ((∑ i, q i * p' i : ℝ) : EReal) - ((G0 p' : ℝ) : EReal) :=
                  le_iSup_of_le p (by rw [EReal.coe_sub])
                calc ((∑ i, p i * q i : ℝ) : EReal) -
                      (⨆ p', ((∑ i, q i * p' i : ℝ) : EReal) - ((G0 p' : ℝ) : EReal))
                    ≤ ((∑ i, p i * q i : ℝ) : EReal) - ((∑ j, q j * p j - G0 p : ℝ) : EReal) :=
                      EReal.sub_le_sub le_rfl this
                  _ = ((G0 p : ℝ) : EReal) := by
                      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff]
                      simp only [mul_comm (q _) (p _)]; ring
              refine le_iSup₂_of_le p hp ?_
              simp only [mul_comm (y0 _) (p _)]; exact le_rfl
            · intro c hc
              refine iSup₂_le fun p _ => ?_
              refine EReal.coe_le_coe_iff.2 ?_
              exact (le_of_eq (Finset.sum_congr rfl fun i _ => mul_comm _ _)).trans (hc p)
        have hK : ∀ x1 x2 x3 : ℝ, (x1, x2, x3) ∈ Kexp ↔
            (0 ≤ x1 ∧ 0 ≤ x2 ∧ ∀ t : ℝ, x3 ≤ x1 * Real.exp t - x2 - x2 * t) := by
          intro x1 x2 x3
          simp only [Kexp, Set.mem_union, Set.mem_ofPred_eq]
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
            · refine ⟨h1.le, h2.le, fun t => ?_⟩
              have hpos : 0 < x1 * Real.exp t / x2 := by positivity
              have hl := Real.log_le_sub_one_of_pos hpos
              have e : Real.log (x1 * Real.exp t / x2) = Real.log (x1 / x2) + t := by
                rw [mul_div_right_comm, Real.log_mul (by positivity) (by positivity), Real.log_exp]
              rw [e] at hl
              have : x2 * (Real.log (x1 / x2) + t) ≤ x2 * (x1 * Real.exp t / x2 - 1) :=
                mul_le_mul_of_nonneg_left hl h2.le
              have e2 : x2 * (x1 * Real.exp t / x2 - 1) = x1 * Real.exp t - x2 := by
                rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ h2.ne', mul_one]
              linarith only [h3, this, e2]
            · subst h2
              refine ⟨h1, le_rfl, fun t => ?_⟩
              have := mul_nonneg h1 (Real.exp_pos t).le
              linarith only [h3, this]
          · rintro ⟨h1, h2, h3⟩
            rcases h2.lt_or_eq with h2 | h2
            · left
              rcases h1.lt_or_eq with h1 | h1
              · refine ⟨h1, h2, ?_⟩
                have := h3 (Real.log (x2 / x1))
                rw [Real.exp_log (by positivity)] at this
                have e : x1 * (x2 / x1) = x2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ h1.ne']
                have e2 : Real.log (x2 / x1) = - Real.log (x1 / x2) := by
                  rw [← Real.log_inv, inv_div]
                rw [e, e2] at this
                linarith only [this]
              · exfalso
                subst h1
                have := h3 ((|x3| + 1) / x2)
                have e : x2 * ((|x3| + 1) / x2) = |x3| + 1 := by
                  rw [mul_div_assoc', mul_div_cancel_left₀ _ h2.ne']
                rw [e] at this
                have h5 := neg_abs_le x3
                linarith only [this, h5, h2]
            · right
              subst h2
              refine ⟨h1, rfl, ?_⟩
              by_contra hx
              replace hx := lt_of_not_ge hx
              have := h3 (Real.log (x3 / (x1 + 1)))
              rw [Real.exp_log (by positivity)] at this
              have e : x1 * (x3 / (x1 + 1)) < x3 := by
                rw [mul_div_assoc', div_lt_iff₀ (by linarith only [h1])]
                linarith only [hx]
              linarith only [this, e]
        have hsum : ∀ f : Fin m → ℝ, ((∑ i, f i : ℝ) : EReal) = ∑ i, (f i : EReal) := fun f =>
          map_sum (⟨⟨fun x : ℝ => (x : EReal), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f
            Finset.univ
        obtain ⟨Q, hQ⟩ : ∃ Q : Vars64 S A m → Prop, Q = fun v =>
            ((∀ s a s', v.2.2.2.2.2.2.2 s a ≤ v.2.2.2.1 s a s' + M.omega b s a * v.2.2.2.2.2.2.1 s a s') ∧
             (∀ s (p : Fin m → A × S → ℝ), v.1 s + ∑ i, (∑ j : A × S, v.2.2.2.2.1 s i j.1 j.2 * p i j -
                v.2.1 s i * g s i (Function.curry (p i))) ≤
                ∑ a, (v.2.2.2.2.2.2.2 s a + M.omega b s a * ((1 - M.γ) / M.γ * v.2.2.2.2.2.1 s a +
                  (1 + Real.log M.γ) / M.γ * v.2.2.1 s a))) ∧
             (∀ s a s' (t : ℝ), v.2.2.2.2.2.2.1 s a s' ≤
                v.1 s' * Real.exp t - v.2.2.1 s a - v.2.2.1 s a * t) ∧
             (∀ s a (t : ℝ), v.2.2.2.2.2.1 s a ≤ 1 * Real.exp t - v.2.2.1 s a - v.2.2.1 s a * t) ∧
             (∀ s a s', ∑ i, v.2.2.2.2.1 s i a s' = v.2.2.2.1 s a s') ∧
             (∀ s, 1 ≤ v.1 s) ∧ (∀ s i, 0 ≤ v.2.1 s i) ∧ (∀ s a, 0 ≤ v.2.2.1 s a)) := ⟨_, rfl⟩
        have key : ∀ v, v ∈ feasible64 M b m g ↔ Q v := by
          rintro ⟨x, ξ, α, y, yi, u, z, w⟩
          rw [hQ]
          dsimp only
          constructor
          · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
            refine ⟨h1, ?_, fun s a s' => ((hK _ _ _).1 (h3 s a s')).2.2,
              fun s a => ((hK _ _ _).1 (h4 s a)).2.2,
              fun s a s' => by rw [← h5 s]; simp [Finset.sum_apply], h6, h7, h8⟩
            intro s p
            have hT : ∀ i, (((∑ j : A × S, yi s i j.1 j.2 * p i j -
                ξ s i * g s i (Function.curry (p i)) : ℝ)) : EReal) ≤
                persp (conj fun q => ((g s i (Function.curry q) : ℝ) : EReal)) (ξ s i)
                  (Function.uncurry (yi s i)) := fun i =>
              (hP (fun q => g s i (Function.curry q)) (ξ s i) (Function.uncurry (yi s i)) (h7 s i)).1 (p i)
            have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hT i
            rw [← hsum] at hs
            have h2s := h2 s
            have hx := h2s.trans (add_le_add (EReal.neg_le_neg_iff.2 hs) le_rfl)
            rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
            linarith only [hx]
          · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
            refine ⟨h1, ?_, fun s a s' => (hK _ _ _).2 ⟨by linarith only [h6 s'], h8 s a, h3 s a s'⟩,
              fun s a => (hK _ _ _).2 ⟨zero_le_one, h8 s a, h4 s a⟩,
              fun s => by funext a s'; simp [Finset.sum_apply, h5], h6, h7, h8⟩
            intro s
            obtain ⟨T, hT⟩ : ∃ T : Fin m → (A × S → ℝ) → ℝ, T = fun i q =>
                ∑ j : A × S, yi s i j.1 j.2 * q j - ξ s i * g s i (Function.curry q) := ⟨_, rfl⟩
            set R := ∑ a, (w s a + M.omega b s a * ((1 - M.γ) / M.γ * u s a +
                  (1 + Real.log M.γ) / M.γ * α s a)) with hR
            have h2' : ∀ p : Fin m → A × S → ℝ, x s + ∑ i, T i (p i) ≤ R := by
              intro p; subst hT; exact h2 s p
            have hbdd : ∀ i, BddAbove (Set.range (T i)) := by
              intro i
              refine ⟨R - x s - ∑ k ∈ Finset.univ.erase i, T k 0, ?_⟩
              rintro _ ⟨q, rfl⟩
              have := h2' (Function.update 0 i q)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self] at this
              have e : ∑ k ∈ Finset.univ.erase i, T k (Function.update (0 : Fin m → A × S → ℝ) i q k) =
                  ∑ k ∈ Finset.univ.erase i, T k 0 :=
                Finset.sum_congr rfl fun k hk => by
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]; rfl
              linarith only [this, e]
            have hcs : x s + ∑ i, (⨆ q, T i q) ≤ R := by
              by_contra hcon
              replace hcon := lt_of_not_ge hcon
              set δ := x s + ∑ i, (⨆ q, T i q) - R with hδ
              have hδpos : 0 < δ := by linarith only [hcon, hδ]
              set ε := δ / (m + 1) with hε
              have hεpos : 0 < ε := by positivity
              have hmε : (m : ℝ) * ε = δ - ε := by
                have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
                rw [eq_sub_iff_add_eq, ← add_one_mul, hε, mul_div_assoc', mul_div_cancel_left₀ _ hm1]
              have hex : ∀ i, ∃ q, (⨆ q, T i q) - ε < T i q := fun i =>
                exists_lt_of_lt_ciSup (by linarith only [hεpos])
              choose p hp using hex
              have h1' := h2' p
              have h3' : ∑ i, ((⨆ q, T i q) - ε) ≤ ∑ i, T i (p i) :=
                Finset.sum_le_sum fun i _ => (hp i).le
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul] at h3'
              linarith only [h1', h3', hmε, hδ, hεpos]
            have hc : ∀ i, persp (conj fun q => ((g s i (Function.curry q) : ℝ) : EReal)) (ξ s i)
                  (Function.uncurry (yi s i)) ≤ (((⨆ q, T i q) : ℝ) : EReal) := fun i =>
              (hP (fun q => g s i (Function.curry q)) (ξ s i) (Function.uncurry (yi s i)) (h7 s i)).2 _
                (fun q => by
                  refine le_trans (le_of_eq ?_) (le_ciSup (hbdd i) q)
                  rw [hT]; rfl)
            have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hc i
            rw [← hsum] at hs
            calc ((x s : ℝ) : EReal) ≤ ((-(∑ i, (⨆ q, T i q)) + R : ℝ) : EReal) :=
                  EReal.coe_le_coe_iff.2 (by linarith only [hcs])
              _ = -(((∑ i, (⨆ q, T i q)) : ℝ) : EReal) + (R : EReal) := by
                  rw [EReal.coe_add, EReal.coe_neg]
              _ ≤ _ := add_le_add (EReal.neg_le_neg_iff.2 hs) le_rfl
        have hset : feasible64 M b m g = {v | Q v} := Set.ext key
        rw [hset]
        constructor
        · intro v hv v' hv' a1 b1 ha hb1 hab
          simp only [Set.mem_ofPred_eq, hQ] at hv hv' ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
          obtain ⟨h1', h2', h3', h4', h5', h6', h7', h8'⟩ := hv'
          simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          have cvx : ∀ {p q p' q' : ℝ}, p ≤ q → p' ≤ q' → a1 * p + b1 * p' ≤ a1 * q + b1 * q' :=
            fun h h' => add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h' hb1)
          refine ⟨fun s a s' => ?_, fun s p => ?_, fun s a s' t => ?_, fun s a t => ?_, fun s a s' => ?_,
            fun s => ?_, fun s i => ?_, fun s a => ?_⟩
          · refine Eq.trans_le ?_ ((cvx (h1 s a s') (h1' s a s')).trans_eq ?_) <;> ring
          · have hv1 := h2 s p
            have hv2 := h2' s p
            have eL : ∀ i, ∑ j : A × S, (a1 * v.2.2.2.2.1 s i j.1 j.2 + b1 * v'.2.2.2.2.1 s i j.1 j.2) *
                  p i j - (a1 * v.2.1 s i + b1 * v'.2.1 s i) * g s i (Function.curry (p i)) =
                a1 * (∑ j : A × S, v.2.2.2.2.1 s i j.1 j.2 * p i j -
                  v.2.1 s i * g s i (Function.curry (p i))) +
                b1 * (∑ j : A × S, v'.2.2.2.2.1 s i j.1 j.2 * p i j -
                  v'.2.1 s i * g s i (Function.curry (p i))) := by
              intro i
              have e : ∑ j : A × S, (a1 * v.2.2.2.2.1 s i j.1 j.2 + b1 * v'.2.2.2.2.1 s i j.1 j.2) *
                  p i j = a1 * ∑ j : A × S, v.2.2.2.2.1 s i j.1 j.2 * p i j +
                    b1 * ∑ j : A × S, v'.2.2.2.2.1 s i j.1 j.2 * p i j := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [e]; ring
            rw [Finset.sum_congr rfl fun i _ => eL i, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.mul_sum]
            have eR : ∑ a, (a1 * v.2.2.2.2.2.2.2 s a + b1 * v'.2.2.2.2.2.2.2 s a +
                M.omega b s a * ((1 - M.γ) / M.γ * (a1 * v.2.2.2.2.2.1 s a + b1 * v'.2.2.2.2.2.1 s a) +
                  (1 + Real.log M.γ) / M.γ * (a1 * v.2.2.1 s a + b1 * v'.2.2.1 s a))) =
                a1 * ∑ a, (v.2.2.2.2.2.2.2 s a + M.omega b s a * ((1 - M.γ) / M.γ * v.2.2.2.2.2.1 s a +
                  (1 + Real.log M.γ) / M.γ * v.2.2.1 s a)) +
                b1 * ∑ a, (v'.2.2.2.2.2.2.2 s a + M.omega b s a * ((1 - M.γ) / M.γ * v'.2.2.2.2.2.1 s a +
                  (1 + Real.log M.γ) / M.γ * v'.2.2.1 s a)) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun a _ => by ring
            rw [eR]
            exact Eq.trans_le (by ring) (cvx hv1 hv2)
          · refine Eq.trans_le ?_ ((cvx (h3 s a s' t) (h3' s a s' t)).trans_eq ?_) <;> ring
          · refine Eq.trans_le ?_ ((cvx (h4 s a t) (h4' s a t)).trans_eq ?_)
            · ring
            · linear_combination Real.exp t * hab
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h5, h5']
          · refine Eq.trans_le ?_ ((cvx (h6 s) (h6' s)).trans_eq ?_)
            · linear_combination -hab
            · ring
          · exact add_nonneg (mul_nonneg ha (h7 s i)) (mul_nonneg hb1 (h7' s i))
          · exact add_nonneg (mul_nonneg ha (h8 s a)) (mul_nonneg hb1 (h8' s a))
        · simp only [hQ, Set.ofPred_and, Set.ofPred_forall]
          repeat' (first
            | apply IsClosed.inter
            | (apply isClosed_iInter; intro _)
            | exact isClosed_le (by fun_prop) (by fun_prop)
            | exact isClosed_eq (by fun_prop) (by fun_prop))
      have hW : ∀ v ∈ feasible64 M b m g, ∀ s, 1 ≤ v.1 s ∧ v.1 s ≤ M.tOp b v.1 s := by
        clear hCC
        intro v hv s
        obtain ⟨x, ξ, α, y, yi, u, z, w⟩ := v
        obtain ⟨hw, hx, hK1, hK2, hysum, hx1, hξ, hα⟩ := hv
        refine ⟨hx1 s, ?_⟩
        show x s ≤ M.tOp b x s
        -- general helper (i)
        have hpersp : ∀ (f : (A × S → ℝ) → ℝ) (p0 : A × S → ℝ), f p0 ≤ 0 → ∀ (t : ℝ), 0 ≤ t →
            ∀ Y : A × S → ℝ, ((∑ j, Y j * p0 j : ℝ) : EReal) ≤
              persp (conj (fun q : A × S → ℝ => ((f q : ℝ) : EReal))) t Y := by
          intro f p0 hf t ht Y
          unfold persp
          split_ifs with h
          · have hc : ((∑ j, (t⁻¹ • Y) j * p0 j - f p0 : ℝ) : EReal) ≤
                conj (fun q : A × S → ℝ => ((f q : ℝ) : EReal)) (t⁻¹ • Y) := by
              unfold conj
              rw [EReal.coe_sub]
              exact le_iSup (fun p : A × S → ℝ => ((∑ i, (t⁻¹ • Y) i * p i : ℝ) : EReal) - ((f p : ℝ) : EReal)) p0
            have h2 : ((∑ j, Y j * p0 j : ℝ) : EReal) = (t : EReal) * ((t⁻¹ * ∑ j, Y j * p0 j : ℝ) : EReal) := by
              rw [← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt h), one_mul]
            rw [h2]
            apply mul_le_mul_of_nonneg_left _ (EReal.coe_nonneg.mpr ht)
            refine le_trans ?_ hc
            apply EReal.coe_le_coe_iff.mpr
            have e : ∑ j, (t⁻¹ • Y) j * p0 j = t⁻¹ * ∑ j, Y j * p0 j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
            rw [e]; exact le_sub_self_iff _ |>.mpr hf
          · have hcG : ∀ q : A × S → ℝ, ((∑ i, q i * p0 i - f p0 : ℝ) : EReal) ≤
                conj (fun q : A × S → ℝ => ((f q : ℝ) : EReal)) q := by
              intro q
              unfold conj
              rw [EReal.coe_sub]
              exact le_iSup (fun p : A × S → ℝ => ((∑ i, q i * p i : ℝ) : EReal) - ((f p : ℝ) : EReal)) p0
            have hmem : p0 ∈ AubinLipschitz.effDom (conj (conj (fun q : A × S → ℝ => ((f q : ℝ) : EReal)))) := by
              show conj (conj (fun q : A × S → ℝ => ((f q : ℝ) : EReal))) p0 ≠ ⊤
              refine ne_top_of_le_ne_top (EReal.coe_ne_top (f p0)) ?_
              unfold conj
              apply iSup_le
              intro q
              have hq := hcG q
              unfold conj at hq
              generalize (⨆ p : A × S → ℝ, ((∑ i, q i * p i : ℝ) : EReal) - ((f p : ℝ) : EReal)) = c at hq ⊢
              induction c using EReal.rec with
              | bot => exact absurd hq (not_le.mpr (EReal.bot_lt_coe _))
              | coe c =>
                rw [← EReal.coe_sub]
                apply EReal.coe_le_coe_iff.mpr
                have hq' := EReal.coe_le_coe_iff.mp hq
                have : ∑ i, p0 i * q i = ∑ i, q i * p0 i :=
                  Finset.sum_congr rfl fun i _ => mul_comm _ _
                rw [this]; exact sub_le_comm.mp hq'
              | top => rw [EReal.sub_top]; exact bot_le
            refine le_trans ?_ (le_iSup₂_of_le p0 hmem le_rfl)
            apply le_of_eq
            congr 1
            exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hγ0 := M.γ_pos
        have hγ1 := M.γ_lt_one
        have hxpos : ∀ s', 0 < x s' := fun s' => lt_of_lt_of_le one_pos (hx1 s')
        unfold SRMDP.tOp
        apply le_csInf ((M.U_nonempty s).image _)
        rintro _ ⟨P, hP, rfl⟩
        have hP' := hP
        rw [hg.2.1 s] at hP'
        obtain ⟨hPs, hgP⟩ := hP'
        have hk1 : 0 ≤ (1 - M.γ) / M.γ := div_nonneg (sub_nonneg.mpr hγ1.le) hγ0.le
        -- (iv)
        have hiv : ∀ a, ∑ s', P a s' * z s a s' + (1 - M.γ) / M.γ * u s a
            + (1 + Real.log M.γ) / M.γ * α s a ≤ ∏ s', x s' ^ (M.γ * P a s') := by
          intro a
          have hPa := hPs a
          have hprod : ∏ s', x s' ^ (M.γ * P a s')
              = Real.exp (M.γ * ∑ s', P a s' * Real.log (x s')) := by
            rw [Finset.mul_sum, Real.exp_sum]
            apply Finset.prod_congr rfl; intro s' _
            rw [Real.rpow_def_of_pos (hxpos s')]; congr 1; ring
          rw [hprod]
          rcases (hα s a).lt_or_eq with ha | ha
          · have hz : ∀ s', z s a s' ≤ α s a * (Real.log (x s') - Real.log (α s a)) := by
              intro s'
              have h := hK1 s a s'
              rcases h with h | h
              · rw [← Real.log_div (hxpos s').ne' ha.ne']; exact h.2.2
              · exact absurd h.2.1 ha.ne'
            have hu : u s a ≤ -(α s a * Real.log (α s a)) := by
              have h := hK2 s a
              rcases h with h | h
              · have := h.2.2; rw [one_div, Real.log_inv, mul_neg] at this; exact this
              · exact absurd h.2.1 ha.ne'
            set L := ∑ s', P a s' * Real.log (x s') with hL
            have hsz : ∑ s', P a s' * z s a s' ≤ α s a * L - α s a * Real.log (α s a) := by
              calc ∑ s', P a s' * z s a s'
                  ≤ ∑ s', P a s' * (α s a * (Real.log (x s') - Real.log (α s a))) :=
                    Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hz s') (hPa.1 s')
                _ = α s a * L - α s a * Real.log (α s a) * ∑ s', P a s' := by
                    rw [hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl; intro s' _; ring
                _ = _ := by rw [hPa.2, mul_one]
            have hu' := mul_le_mul_of_nonneg_left hu hk1
            have hβ : 0 < α s a / M.γ := div_pos ha hγ0
            have key := Real.add_one_le_exp (M.γ * L - Real.log (α s a / M.γ))
            have hexp : Real.exp (M.γ * L)
                = α s a / M.γ * Real.exp (M.γ * L - Real.log (α s a / M.γ)) := by
              rw [Real.exp_sub, Real.exp_log hβ, mul_div_cancel₀ _ hβ.ne']
            have hlogβ : Real.log (α s a / M.γ) = Real.log (α s a) - Real.log M.γ :=
              Real.log_div ha.ne' hγ0.ne'
            have hlhs : α s a * L - α s a * Real.log (α s a)
                + (1 - M.γ) / M.γ * (-(α s a * Real.log (α s a))) + (1 + Real.log M.γ) / M.γ * α s a
                = α s a / M.γ * (M.γ * L - Real.log (α s a / M.γ) + 1) := by
              have hγinv : M.γ * M.γ⁻¹ = 1 := mul_inv_cancel₀ hγ0.ne'
              rw [hlogβ]; linear_combination (α s a * Real.log (α s a) - α s a * L) * hγinv
            rw [hexp]
            calc _ ≤ α s a * L - α s a * Real.log (α s a)
                  + (1 - M.γ) / M.γ * (-(α s a * Real.log (α s a))) + (1 + Real.log M.γ) / M.γ * α s a :=
                  add_le_add (add_le_add hsz hu') le_rfl
              _ = _ := hlhs
              _ ≤ _ := mul_le_mul_of_nonneg_left key hβ.le
          · have hz : ∀ s', z s a s' ≤ 0 := by
              intro s'
              have h := hK1 s a s'
              rcases h with h | h
              · exact absurd h.2.1 (by rw [← ha]; exact lt_irrefl 0)
              · exact h.2.2
            have hu : u s a ≤ 0 := by
              have h := hK2 s a
              rcases h with h | h
              · exact absurd h.2.1 (by rw [← ha]; exact lt_irrefl 0)
              · exact h.2.2
            have hsz : ∑ s', P a s' * z s a s' ≤ 0 :=
              Finset.sum_nonpos fun s' _ => mul_nonpos_of_nonneg_of_nonpos (hPa.1 s') (hz s')
            have hu' := mul_nonpos_of_nonneg_of_nonpos hk1 hu
            rw [← ha, mul_zero, add_zero]
            exact (add_nonpos hsz hu').trans (Real.exp_pos _).le
        -- (i)+(ii)
        have hT : ∀ i, ((∑ j : A × S, Function.uncurry (yi s i) j * Function.uncurry P j : ℝ) : EReal) ≤
            persp (conj (fun q : A × S → ℝ => ((g s i (Function.curry q) : ℝ) : EReal))) (ξ s i)
              (Function.uncurry (yi s i)) := by
          intro i
          exact hpersp (fun q => g s i (Function.curry q)) (Function.uncurry P)
            (hgP i) (ξ s i) (hξ s i) _
        have hcoe : ∀ (c : Fin m → ℝ), ((∑ i, c i : ℝ) : EReal) = ∑ i, ((c i : ℝ) : EReal) := by
          intro c
          exact map_sum (⟨⟨((↑) : ℝ → EReal), EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) c Finset.univ
        set T := ∑ i, ∑ j : A × S, Function.uncurry (yi s i) j * Function.uncurry P j with hTdef
        have hTsum : ((T : ℝ) : EReal) ≤ ∑ i, persp (conj (fun q : A × S → ℝ =>
            ((g s i (Function.curry q) : ℝ) : EReal))) (ξ s i) (Function.uncurry (yi s i)) := by
          rw [hTdef, hcoe]; exact Finset.sum_le_sum fun i _ => hT i
        have h1 := hx s
        have h2 : ((x s : ℝ) : EReal) ≤ ((-T + ∑ a, (w s a + M.omega b s a *
            ((1 - M.γ) / M.γ * u s a + (1 + Real.log M.γ) / M.γ * α s a)) : ℝ) : EReal) := by
          rw [EReal.coe_add, EReal.coe_neg]
          exact le_trans h1 (add_le_add (EReal.neg_le_neg_iff.mpr hTsum) le_rfl)
        have h3 := EReal.coe_le_coe_iff.mp h2
        have hTeq : T = ∑ a, ∑ s', y s a s' * P a s' := by
          rw [hTdef, Finset.sum_comm, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro s' _
          rw [← Finset.sum_mul, ← hysum s]
          rw [Finset.sum_apply, Finset.sum_apply]; rfl
        have hper : ∀ a, w s a + M.omega b s a * ((1 - M.γ) / M.γ * u s a
            + (1 + Real.log M.γ) / M.γ * α s a) - ∑ s', y s a s' * P a s'
            ≤ M.omega b s a * ∏ s', x s' ^ (M.γ * P a s') := by
          intro a
          have hPa := hPs a
          have hω : 0 ≤ M.omega b s a := by unfold SRMDP.omega expB; positivity
          have hw' : w s a ≤ ∑ s', y s a s' * P a s' + M.omega b s a * ∑ s', P a s' * z s a s' := by
            calc w s a = ∑ s', P a s' * w s a := by rw [← Finset.sum_mul, hPa.2, one_mul]
              _ ≤ ∑ s', P a s' * (y s a s' + M.omega b s a * z s a s') :=
                  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hw s a s') (hPa.1 s')
              _ = _ := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl; intro s' _; ring
          calc _ ≤ (∑ s', y s a s' * P a s' + M.omega b s a * ∑ s', P a s' * z s a s')
                + M.omega b s a * ((1 - M.γ) / M.γ * u s a + (1 + Real.log M.γ) / M.γ * α s a)
                - ∑ s', y s a s' * P a s' := sub_le_sub_right (add_le_add hw' le_rfl) _
            _ = M.omega b s a * (∑ s', P a s' * z s a s' + (1 - M.γ) / M.γ * u s a
                + (1 + Real.log M.γ) / M.γ * α s a) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hiv a) hω
        rw [hTeq] at h3
        have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hper a
        rw [Finset.sum_sub_distrib] at this
        exact h3.trans ((neg_add_eq_sub _ _).le.trans this)
      have hRel : ∀ (Pb : A → S → ℝ),
          Pb ∈ intrinsicInterior ℝ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} →
          Pb ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} ∧
          ∀ Q ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S},
            ∃ ε : ℝ, 0 < ε ∧ Pb + ε • (Pb - Q) ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} := by
        intro Pb hPb
        clear hCC hW
        have hPs : Pb ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} := intrinsicInterior_subset hPb
        refine ⟨hPs, fun Q hQ => ?_⟩
        obtain ⟨y, hy, hyx⟩ := mem_intrinsicInterior.mp hPb
        have hmem : ∀ ε : ℝ, Pb + ε • (Pb - Q) ∈
            affineSpan ℝ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} := by
          intro ε
          have h1 := subset_affineSpan ℝ _ hPs
          have h2 := subset_affineSpan ℝ _ hQ
          have := AffineMap.lineMap_mem (-ε) h1 h2
          convert this using 1
          rw [AffineMap.lineMap_apply]
          simp only [vsub_eq_sub, vadd_eq_add]
          module
        let c : ℝ → affineSpan ℝ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} :=
          fun ε => ⟨Pb + ε • (Pb - Q), hmem ε⟩
        have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
        have hc0 : c 0 = y := Subtype.ext (by simp [c, hyx])
        have hn : c ⁻¹' interior ((↑) ⁻¹' {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} :
            Set (affineSpan ℝ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S})) ∈ nhds (0 : ℝ) :=
          hc.continuousAt.preimage_mem_nhds (by rw [hc0]; exact isOpen_interior.mem_nhds hy)
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
        refine ⟨r / 2, by positivity, ?_⟩
        have h3 : r / 2 ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
        have := interior_subset (hball h3)
        exact this
      have hLag : ∀ (k : ℕ) (h : Fin k → (A → S → ℝ) → ℝ) (C : Set (A → S → ℝ)) (Pb : A → S → ℝ),
          Convex ℝ C → Pb ∈ C →
          (∀ Q ∈ C, ∃ ε : ℝ, 0 < ε ∧ Pb + ε • (Pb - Q) ∈ C) →
          (∀ i, ConvexOn ℝ Set.univ (h i)) →
          (∀ i, ((∃ φ : (A → S → ℝ) →ᵃ[ℝ] ℝ, ⇑φ = h i) → h i Pb ≤ 0) ∧
            ((¬ ∃ φ : (A → S → ℝ) →ᵃ[ℝ] ℝ, ⇑φ = h i) → h i Pb < 0)) →
          ∀ (Φ : (A → S → ℝ) → ℝ), ConvexOn ℝ C Φ → ∀ v : ℝ,
          (∀ P ∈ C, (∀ i, h i P ≤ 0) → v ≤ Φ P) →
          ∃ ξ : Fin k → ℝ, (∀ i, 0 ≤ ξ i) ∧ ∀ P ∈ C, v ≤ Φ P + ∑ i, ξ i * h i P := by
        clear hCC hW hRel
        intro k h C Pb hC hPb hext hconv haff Φ hΦ v hfeas
        have haffline : ∀ (φ : (A → S → ℝ) →ᵃ[ℝ] ℝ) (ε : ℝ) (Q : A → S → ℝ),
            φ (Pb + ε • (Pb - Q)) = (1 + ε) * φ Pb - ε * φ Q := by
          intro φ ε Q
          have e : Pb + ε • (Pb - Q) = (1 + ε) • Pb + (-ε) • Q := by
            rw [smul_sub, add_smul, one_smul, neg_smul]; abel
          rw [e, Convex.combo_affine_apply (by ring), smul_eq_mul, smul_eq_mul]; ring
        have hE : ∀ (C : Set (A → S → ℝ)) (F : (A → S → ℝ) → ℝ) (ℓ : (A → S → ℝ) →ᵃ[ℝ] ℝ) (v : ℝ),
            Convex ℝ C → (∀ Q ∈ C, ∃ ε : ℝ, 0 < ε ∧ Pb + ε • (Pb - Q) ∈ C) → ℓ Pb = 0 →
            ConvexOn ℝ C F → (∀ P ∈ C, ℓ P = 0 → v ≤ F P) →
            ∃ θ : ℝ, ∀ P ∈ C, v ≤ F P + θ * ℓ P := by
          intro C F ℓ v hC hext hℓ hF hfe
          have hneg : ∀ Q ∈ C, ∃ R ∈ C, ∃ ε : ℝ, 0 < ε ∧ ℓ R = -ε * ℓ Q := by
            intro Q hQ
            obtain ⟨ε, hε, hR⟩ := hext Q hQ
            exact ⟨_, hR, ε, hε, by rw [haffline ℓ ε Q, hℓ]; ring⟩
          by_cases hpos : ∃ P ∈ C, 0 < ℓ P
          · obtain ⟨P0, hP0C, hP0⟩ := hpos
            obtain ⟨Q0, hQ0C, ε0, hε0, hQ0⟩ := hneg P0 hP0C
            have hQ0neg : ℓ Q0 < 0 := by rw [hQ0, neg_mul]; exact neg_neg_of_pos (mul_pos hε0 hP0)
            have key : ∀ P ∈ C, 0 < ℓ P → ∀ Q ∈ C, ℓ Q < 0 →
                (v - F P) / ℓ P ≤ (F Q - v) / (-ℓ Q) := by
              intro P hP hlP Q hQ hlQ
              have hd : 0 < ℓ P - ℓ Q := sub_pos.mpr (hlQ.trans hlP)
              have hw1 : 0 ≤ ℓ P / (ℓ P - ℓ Q) := div_nonneg hlP.le hd.le
              have hw2 : 0 ≤ -ℓ Q / (ℓ P - ℓ Q) := div_nonneg (neg_nonneg.mpr hlQ.le) hd.le
              have hw : ℓ P / (ℓ P - ℓ Q) + -ℓ Q / (ℓ P - ℓ Q) = 1 := by
                rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
              have hRC := hC hQ hP hw1 hw2 hw
              have hlR : ℓ ((ℓ P / (ℓ P - ℓ Q)) • Q + (-ℓ Q / (ℓ P - ℓ Q)) • P) = 0 := by
                rw [Convex.combo_affine_apply hw, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
                  div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]
                left; ring
              have h1 := hfe _ hRC hlR
              have h2 := hF.2 hQ hP hw1 hw2 hw
              have h3 := h1.trans h2
              rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
                le_div_iff₀ hd] at h3
              rw [div_le_div_iff₀ hlP (neg_pos.mpr hlQ)]
              linear_combination h3
            have hbdd : BddAbove ((fun P => (v - F P) / ℓ P) '' {P | P ∈ C ∧ 0 < ℓ P}) :=
              ⟨(F Q0 - v) / (-ℓ Q0), by
                rintro _ ⟨P, ⟨hP, hlP⟩, rfl⟩
                exact key P hP hlP Q0 hQ0C hQ0neg⟩
            have hne : ((fun P => (v - F P) / ℓ P) '' {P | P ∈ C ∧ 0 < ℓ P}).Nonempty :=
              ⟨_, ⟨P0, ⟨hP0C, hP0⟩, rfl⟩⟩
            refine ⟨sSup ((fun P => (v - F P) / ℓ P) '' {P | P ∈ C ∧ 0 < ℓ P}), fun P hP => ?_⟩
            rcases lt_trichotomy (ℓ P) 0 with hlt | heq | hgt
            · have : sSup ((fun P => (v - F P) / ℓ P) '' {P | P ∈ C ∧ 0 < ℓ P}) ≤
                  (F P - v) / (-ℓ P) := by
                apply csSup_le hne
                rintro _ ⟨P', ⟨hP', hlP'⟩, rfl⟩
                exact key P' hP' hlP' P hP hlt
              rw [le_div_iff₀ (neg_pos.mpr hlt)] at this
              linear_combination this
            · rw [heq, mul_zero, add_zero]; exact hfe P hP heq
            · have : (v - F P) / ℓ P ≤ sSup ((fun P => (v - F P) / ℓ P) '' {P | P ∈ C ∧ 0 < ℓ P}) :=
                le_csSup hbdd ⟨P, ⟨hP, hgt⟩, rfl⟩
              rw [div_le_iff₀ hgt] at this
              linear_combination this
          · push Not at hpos
            refine ⟨0, fun P hP => ?_⟩
            have h0 : ℓ P = 0 := by
              obtain ⟨R, hR, ε, hε, hRe⟩ := hneg P hP
              have h1 := hpos R hR
              have h2 := hpos P hP
              rw [hRe, neg_mul, neg_nonpos] at h1
              exact le_antisymm h2 ((mul_nonneg_iff_of_pos_left hε).mp h1)
            rw [h0, mul_zero, add_zero]; exact hfe P hP h0
        have G : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
            ∀ (h : ι → (A → S → ℝ) → ℝ) (C : Set (A → S → ℝ)), Convex ℝ C → Pb ∈ C →
            (∀ Q ∈ C, ∃ ε : ℝ, 0 < ε ∧ Pb + ε • (Pb - Q) ∈ C) →
            (∀ i, ConvexOn ℝ C (h i)) → (∀ i, h i Pb ≤ 0) →
            (∀ i, h i Pb = 0 → ∃ φ : (A → S → ℝ) →ᵃ[ℝ] ℝ, ⇑φ = h i) →
            ∀ (Φ : (A → S → ℝ) → ℝ), ConvexOn ℝ C Φ → ∀ v : ℝ,
            (∀ P ∈ C, (∀ i, h i P ≤ 0) → v ≤ Φ P) →
            ∃ ξ : ι → ℝ, (∀ i, 0 ≤ ξ i) ∧ ∀ P ∈ C, v ≤ Φ P + ∑ i, ξ i * h i P := by
          intro n
          induction n using Nat.strong_induction_on with
          | _ n IH =>
          intro ι _ _ hcard h C hC hPb hext hconv hle hzero Φ hΦ v hfeas
          let 𝒜 : Set ((ι → ℝ) × ℝ) := {p | ∃ P ∈ C, (∀ i, h i P ≤ p.1 i) ∧ Φ P ≤ p.2}
          let 𝔅 : Set ((ι → ℝ) × ℝ) := {p | (∀ i, p.1 i < 0) ∧ p.2 < v}
          have h𝒜 : Convex ℝ 𝒜 := by
            rintro p ⟨P, hP, hP1, hP2⟩ q ⟨Q, hQ, hQ1, hQ2⟩ a b ha hb hab
            refine ⟨a • P + b • Q, hC hP hQ ha hb hab, fun i => ?_, ?_⟩
            · have := (hconv i).2 hP hQ ha hb hab
              simp only [smul_eq_mul] at this
              simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact this.trans (add_le_add (mul_le_mul_of_nonneg_left (hP1 i) ha)
                (mul_le_mul_of_nonneg_left (hQ1 i) hb))
            · have := hΦ.2 hP hQ ha hb hab
              simp only [smul_eq_mul] at this
              simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              exact this.trans (add_le_add (mul_le_mul_of_nonneg_left hP2 ha)
                (mul_le_mul_of_nonneg_left hQ2 hb))
          have h𝔅 : Convex ℝ 𝔅 := by
            rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ a b ha hb hab
            refine ⟨fun i => ?_, ?_⟩
            · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact lt_of_le_of_lt (le_trans (add_le_add
                (mul_le_mul_of_nonneg_left (le_max_left (p.1 i) (q.1 i)) ha)
                (mul_le_mul_of_nonneg_left (le_max_right (p.1 i) (q.1 i)) hb))
                (by rw [← add_mul, hab, one_mul])) (max_lt (hp1 i) (hq1 i))
            · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
              exact lt_of_le_of_lt (le_trans (add_le_add
                (mul_le_mul_of_nonneg_left (le_max_left p.2 q.2) ha)
                (mul_le_mul_of_nonneg_left (le_max_right p.2 q.2) hb))
                (by rw [← add_mul, hab, one_mul])) (max_lt hp2 hq2)
          have h𝔅o : IsOpen 𝔅 := by
            have : 𝔅 = (⋂ i, {p : (ι → ℝ) × ℝ | p.1 i < 0}) ∩ {p | p.2 < v} := by
              ext p; simp only [𝔅, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
            rw [this]
            exact (isOpen_iInter_of_finite fun i => isOpen_lt ((continuous_apply i).comp continuous_fst) continuous_const).inter
              (isOpen_lt continuous_snd continuous_const)
          have hdisj : Disjoint 𝔅 𝒜 := by
            rw [Set.disjoint_left]
            rintro p ⟨hp1, hp2⟩ ⟨P, hP, hP1, hP2⟩
            have := hfeas P hP (fun i => (hP1 i).trans (hp1 i).le)
            exact lt_irrefl v ((this.trans hP2).trans_lt hp2)
          obtain ⟨f, s, hf𝔅, hf𝒜⟩ := geometric_hahn_banach_open h𝔅 h𝔅o h𝒜 hdisj
          set lam : ι → ℝ := fun i => f ((fun j => if i = j then (1:ℝ) else 0), (0:ℝ)) with hlam
          set μ : ℝ := f ((0 : ι → ℝ), (1:ℝ)) with hμ
          have hfdec : ∀ u t, f (u, t) = ∑ i, lam i * u i + μ * t := by
            intro u t
            have e1 : (u, t) = (u, (0:ℝ)) + t • ((0 : ι → ℝ), (1:ℝ)) := by ext <;> simp
            rw [e1, map_add, map_smul, smul_eq_mul]
            have e2 : f (u, 0) = ∑ i, lam i * u i := by
              have := LinearMap.pi_apply_eq_sum_univ
                ((f : (ι → ℝ) × ℝ →L[ℝ] ℝ).toLinearMap.comp (LinearMap.inl ℝ (ι → ℝ) ℝ)) u
              simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
                ContinuousLinearMap.coe_coe, smul_eq_mul] at this
              rw [this]; exact Finset.sum_congr rfl (fun i _ => by rw [hlam, mul_comm])
            rw [e2, mul_comm]
          have hpt : ((fun i => h i Pb), Φ Pb) ∈ 𝒜 := ⟨Pb, hPb, fun i => le_rfl, le_rfl⟩
          have hs0 := hf𝒜 _ hpt
          have hlam0 : ∀ i, 0 ≤ lam i := by
            intro i
            by_contra hneg
            push Not at hneg
            set c := (f ((fun i => h i Pb), Φ Pb) - s + 1) / (-lam i) with hc
            have hc0 : 0 ≤ c := div_nonneg (add_nonneg (sub_nonneg.mpr hs0) zero_le_one)
              (neg_nonneg.mpr hneg.le)
            have hmem : ((fun i => h i Pb), Φ Pb) + c • ((fun j => if i = j then (1:ℝ) else 0), (0:ℝ))
                ∈ 𝒜 := by
              refine ⟨Pb, hPb, fun j => ?_, ?_⟩
              · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                exact le_add_of_nonneg_right (mul_nonneg hc0 (by split_ifs <;> norm_num))
              · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, le_refl]
            have := hf𝒜 _ hmem
            rw [map_add, map_smul, smul_eq_mul] at this
            change _ ≤ _ + c * lam i at this
            have hcl : c * lam i = -(f ((fun i => h i Pb), Φ Pb) - s + 1) := by
              rw [hc, div_mul_eq_mul_div, div_eq_iff (neg_pos.mpr hneg).ne']; ring
            linarith only [this, hcl]
          have hμ0 : 0 ≤ μ := by
            by_contra hneg
            push Not at hneg
            set c := (f ((fun i => h i Pb), Φ Pb) - s + 1) / (-μ) with hc
            have hc0 : 0 ≤ c := div_nonneg (add_nonneg (sub_nonneg.mpr hs0) zero_le_one)
              (neg_nonneg.mpr hneg.le)
            have hmem : ((fun i => h i Pb), Φ Pb) + c • ((0 : ι → ℝ), (1:ℝ)) ∈ 𝒜 := by
              refine ⟨Pb, hPb, fun j => ?_, ?_⟩
              · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, le_refl]
              · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
                exact le_add_of_nonneg_right (by rw [mul_one]; exact hc0)
            have := hf𝒜 _ hmem
            rw [map_add, map_smul, smul_eq_mul, ← hμ] at this
            have hcl : c * μ = -(f ((fun i => h i Pb), Φ Pb) - s + 1) := by
              rw [hc, div_mul_eq_mul_div, div_eq_iff (neg_pos.mpr hneg).ne']; ring
            linarith only [this, hcl]
          have hL0 : 0 ≤ ∑ i, lam i := Finset.sum_nonneg (fun i _ => hlam0 i)
          have hsv : μ * v ≤ s := by
            by_contra hlt
            push Not at hlt
            set δ := (μ * v - s) / (∑ i, lam i + μ + 1) with hδ
            have hD : 0 < ∑ i, lam i + μ + 1 := add_pos_of_nonneg_of_pos (add_nonneg hL0 hμ0) one_pos
            have hδ0 : 0 < δ := div_pos (sub_pos.mpr hlt) hD
            have hδe : δ * (∑ i, lam i + μ + 1) = μ * v - s := by rw [hδ]; exact div_mul_cancel₀ _ hD.ne'
            have hmem : ((fun _ => -δ), v - δ) ∈ 𝔅 :=
              ⟨fun i => show -δ < 0 from neg_neg_of_pos hδ0, show v - δ < v from sub_lt_self v hδ0⟩
            have := hf𝔅 _ hmem
            rw [hfdec, ← Finset.sum_mul] at this
            linarith only [this, hδe, hδ0]
          have hineq : ∀ P ∈ C, μ * v ≤ ∑ i, lam i * h i P + μ * Φ P := by
            intro P hP
            have := hf𝒜 ((fun i => h i P), Φ P) ⟨P, hP, fun i => le_rfl, le_rfl⟩
            rw [hfdec] at this
            exact hsv.trans this
          rcases hμ0.lt_or_eq with hμpos | hμzero
          · refine ⟨fun i => lam i / μ, fun i => div_nonneg (hlam0 i) hμpos.le, fun P hP => ?_⟩
            have h1 := hineq P hP
            have e : ∑ i, lam i / μ * h i P = (∑ i, lam i * h i P) / μ := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
            rw [e]
            have : v - Φ P ≤ (∑ i, lam i * h i P) / μ := by
              rw [le_div_iff₀ hμpos]; linear_combination h1
            linarith only [this]
          · have hne : ∃ i0, lam i0 ≠ 0 := by
              by_contra hall
              push Not at hall
              have hmem : ((fun _ => (-1:ℝ)), v - 1) ∈ 𝔅 :=
                ⟨fun i => show (-1:ℝ) < 0 from neg_one_lt_zero, show v - 1 < v from sub_one_lt v⟩
              have h1 := hf𝔅 _ hmem
              rw [hfdec] at h1 hs0
              simp only [hall, zero_mul, Finset.sum_const_zero, ← hμzero, zero_add] at h1 hs0
              exact lt_irrefl _ (h1.trans_le hs0)
            obtain ⟨i0, hi0⟩ := hne
            have hi0pos : 0 < lam i0 := lt_of_le_of_ne (hlam0 i0) (Ne.symm hi0)
            have hψ : ∀ P ∈ C, 0 ≤ ∑ i, lam i * h i P := by
              intro P hP
              have := hineq P hP
              rw [← hμzero] at this
              simpa only [zero_mul, add_zero] using this
            have hPb0 : ∀ i, lam i * h i Pb = 0 := by
              have hnp : ∀ i ∈ Finset.univ, lam i * h i Pb ≤ 0 := fun i _ =>
                mul_nonpos_of_nonneg_of_nonpos (hlam0 i) (hle i)
              have := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp
                (le_antisymm (Finset.sum_nonpos hnp) (hψ Pb hPb))
              intro i; exact this i (Finset.mem_univ _)
            have hi0z : h i0 Pb = 0 := by
              rcases mul_eq_zero.mp (hPb0 i0) with h1 | h1
              · exact absurd h1 hi0
              · exact h1
            obtain ⟨φ0, hφ0⟩ := hzero i0 hi0z
            have hψaff : ∀ i, ∀ (ε : ℝ) Q, lam i * h i (Pb + ε • (Pb - Q)) = -ε * (lam i * h i Q) := by
              intro i ε Q
              rcases mul_eq_zero.mp (hPb0 i) with h1 | h1
              · rw [h1]; ring
              · obtain ⟨φ, hφ⟩ := hzero i h1
                rw [← hφ, haffline φ, hφ, h1]; ring
            have hψ0 : ∀ Q ∈ C, ∑ i, lam i * h i Q = 0 := by
              intro Q hQ
              obtain ⟨ε, hε, hR⟩ := hext Q hQ
              have h1 := hψ _ hR
              simp_rw [hψaff] at h1
              rw [← Finset.mul_sum] at h1
              have h2 := hψ Q hQ
              rw [neg_mul, neg_nonneg] at h1
              exact le_antisymm (by
                by_contra hc
                exact absurd h1 (not_le.mpr (mul_pos hε (lt_of_not_ge hc)))) h2
            let C' : Set (A → S → ℝ) := {P | P ∈ C ∧ h i0 P = 0}
            have hC' : Convex ℝ C' := by
              rintro P ⟨hP, hP0⟩ Q ⟨hQ, hQ0⟩ a b ha hb hab
              refine ⟨hC hP hQ ha hb hab, ?_⟩
              rw [← hφ0, Convex.combo_affine_apply hab, hφ0, hP0, hQ0, smul_zero, smul_zero, add_zero]
            have hPb' : Pb ∈ C' := ⟨hPb, hi0z⟩
            have hext' : ∀ Q ∈ C', ∃ ε : ℝ, 0 < ε ∧ Pb + ε • (Pb - Q) ∈ C' := by
              rintro Q ⟨hQ, hQ0⟩
              obtain ⟨ε, hε, hR⟩ := hext Q hQ
              refine ⟨ε, hε, hR, ?_⟩
              rw [← hφ0, haffline, hφ0, hi0z, hQ0]; ring
            have hcard' : Fintype.card {j // j ≠ i0} < n :=
              hcard ▸ Fintype.card_subtype_lt (p := fun j => j ≠ i0) (x := i0) (not_not.mpr rfl)
            obtain ⟨ξ', hξ'0, hξ'⟩ := IH _ hcard' {j // j ≠ i0} rfl (fun j => h j.1) C' hC' hPb' hext'
              (fun j => (hconv j.1).subset (fun P hP => hP.1) hC') (fun j => hle j.1)
              (fun j hj => hzero j.1 hj) Φ (hΦ.subset (fun P hP => hP.1) hC') v (by
                intro P hP hPle
                apply hfeas P hP.1
                intro i
                by_cases hi : i = i0
                · subst hi; exact hP.2.le
                · exact hPle ⟨i, hi⟩)
            have hF : ConvexOn ℝ C (fun P => Φ P + ∑ j : {j // j ≠ i0}, ξ' j * h j.1 P) := by
              refine ⟨hC, ?_⟩
              intro P hP Q hQ a b ha hb hab
              have e1 := hΦ.2 hP hQ ha hb hab
              have e2 : ∑ j : {j // j ≠ i0}, ξ' j * h j.1 (a • P + b • Q) ≤
                  a * ∑ j : {j // j ≠ i0}, ξ' j * h j.1 P + b * ∑ j : {j // j ≠ i0}, ξ' j * h j.1 Q := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                apply Finset.sum_le_sum
                intro j _
                have := (hconv j.1).2 hP hQ ha hb hab
                simp only [smul_eq_mul] at this
                exact (mul_le_mul_of_nonneg_left this (hξ'0 j)).trans_eq (by ring)
              simp only [smul_eq_mul] at e1 ⊢
              linarith only [e1, e2]
            obtain ⟨θ, hθ⟩ := hE C _ φ0 v hC hext (by rw [hφ0]; exact hi0z) hF (by
              intro P hP hP0
              rw [hφ0] at hP0
              exact hξ' P ⟨hP, hP0⟩)
            refine ⟨fun i => if hi : i = i0 then max θ 0 else
              ξ' ⟨i, hi⟩ + (max (-θ) 0 / lam i0) * lam i, ?_, ?_⟩
            · intro i
              dsimp only
              split_ifs with hi
              · exact le_max_right _ _
              · exact add_nonneg (hξ'0 _)
                  (mul_nonneg (div_nonneg (le_max_right _ _) hi0pos.le) (hlam0 i))
            · intro P hP
              have h1 := hθ P hP
              rw [hφ0] at h1
              have h2 := hψ0 P hP
              rw [Fintype.sum_eq_add_sum_subtype_ne _ i0] at h2 ⊢
              beta_reduce
              rw [dif_pos rfl]
              have e3 : ∑ j : {j // j ≠ i0}, (if hi : j.1 = i0 then max θ 0 else
                  ξ' ⟨j.1, hi⟩ + (max (-θ) 0 / lam i0) * lam j.1) * h j.1 P =
                  ∑ j : {j // j ≠ i0}, ξ' j * h j.1 P +
                    (max (-θ) 0 / lam i0) * ∑ j : {j // j ≠ i0}, lam j.1 * h j.1 P := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [dif_neg j.2]
                ring
              rw [e3]
              have e4 : (max (-θ) 0 / lam i0) * ∑ j : {j // j ≠ i0}, lam j.1 * h j.1 P =
                  -(max (-θ) 0) * h i0 P := by
                rw [show ∑ j : {j // j ≠ i0}, lam j.1 * h j.1 P = -(lam i0 * h i0 P) by linear_combination h2]
                rw [div_mul_eq_mul_div, div_eq_iff hi0pos.ne']; ring
              rw [e4]
              have hmax : max θ 0 - max (-θ) 0 = θ := by
                rcases le_total θ 0 with hθ0 | hθ0
                · rw [max_eq_right hθ0, max_eq_left (neg_nonneg.mpr hθ0)]; ring
                · rw [max_eq_left hθ0, max_eq_right (neg_nonpos.mpr hθ0)]; ring
              have e5 : max θ 0 * h i0 P - max (-θ) 0 * h i0 P = θ * h i0 P := by
                rw [← sub_mul, hmax]
              linarith only [h1, e5]
        obtain ⟨ξ, hξ0, hξ⟩ := G k (Fin k) (Fintype.card_fin k) h C hC hPb hext
          (fun i => (hconv i).subset (Set.subset_univ _) hC)
          (fun i => by
            by_cases ha : ∃ φ : (A → S → ℝ) →ᵃ[ℝ] ℝ, ⇑φ = h i
            · exact (haff i).1 ha
            · exact ((haff i).2 ha).le)
          (fun i hi0 => by
            by_contra ha
            exact absurd hi0 ((haff i).2 ha).ne) Φ hΦ v hfeas
        exact ⟨ξ, hξ0, hξ⟩
      have hSand : ∀ (k : ℕ) (f : Fin k → (A × S → ℝ) → ℝ) (C : Set (A × S → ℝ)),
          (∀ i, ConvexOn ℝ Set.univ (f i)) → Convex ℝ C → C.Nonempty →
          ∀ (G : (A × S → ℝ) → ℝ), ConvexOn ℝ C G → ∀ v : ℝ,
          (∀ P ∈ C, v ≤ G P + ∑ i, f i P) →
          ∃ (y : Fin k → A × S → ℝ) (c : Fin k → ℝ),
            (∀ i P, c i + ∑ j, y i j * P j ≤ f i P) ∧
            ∀ P ∈ C, v ≤ G P + ∑ i, (c i + ∑ j, y i j * P j) := by
        clear hCC hW hRel hLag
        have two : ∀ (f : (A × S → ℝ) → ℝ) (C : Set (A × S → ℝ)) (G' : (A × S → ℝ) → ℝ) (v : ℝ),
            ConvexOn ℝ Set.univ f → C.Nonempty → ConvexOn ℝ C G' →
            (∀ P ∈ C, v ≤ G' P + f P) →
            ∃ (y : A × S → ℝ) (c : ℝ), (∀ P, c + ∑ j, y j * P j ≤ f P) ∧
              ∀ P ∈ C, v ≤ G' P + (c + ∑ j, y j * P j) := by
          classical
          intro f C G' v hf hCne hG hv
          have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
          set O : Set ((A × S → ℝ) × ℝ) := {p | p.1 ∈ Set.univ ∧ f p.1 < p.2} with hOdef
          set T : Set ((A × S → ℝ) × ℝ) := {p | p.1 ∈ C ∧ p.2 ≤ (fun P => v - G' P) p.1} with hTdef
          have hOo : IsOpen O := by
            simp only [hOdef, Set.mem_univ, true_and]
            exact isOpen_lt (hcont.comp continuous_fst) continuous_snd
          have hOc : Convex ℝ O := hf.convex_strict_epigraph
          have hTc : Convex ℝ T := by
            have : ConcaveOn ℝ C (fun P => v - G' P) := (concaveOn_const v hG.1).sub hG
            exact this.convex_hypograph
          have hdisj : Disjoint O T := by
            rw [Set.disjoint_left]
            rintro ⟨P, t⟩ hO hT
            simp only [hOdef, hTdef, Set.mem_setOf_eq] at hO hT
            have := hv P hT.1
            linarith [hO.2, hT.2]
          obtain ⟨φ, u, hφO, hφT⟩ := geometric_hahn_banach_open hOc hOo hTc hdisj
          set τ := φ ((0 : A × S → ℝ), (1 : ℝ)) with hτ
          have hφ : ∀ P t, φ (P, t) = φ (P, 0) + t * τ := by
            intro P t
            have e : ((P, 0) + t • ((0 : A × S → ℝ), (1 : ℝ)) : (A × S → ℝ) × ℝ) = (P, t) := by
              rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, smul_eq_mul, mul_one, zero_add]
            rw [← e, map_add, map_smul, smul_eq_mul]
          have hO' : ∀ P t, f P < t → φ (P, 0) + t * τ < u := by
            intro P t ht
            rw [← hφ]
            exact hφO _ ⟨Set.mem_univ _, ht⟩
          have hT' : ∀ Q ∈ C, u ≤ φ (Q, 0) + (v - G' Q) * τ := by
            intro Q hQ
            rw [← hφ]
            exact hφT _ ⟨hQ, le_refl _⟩
          obtain ⟨Q0, hQ0⟩ := hCne
          have hτneg : τ < 0 := by
            have h1 := hO' Q0 (f Q0 + 1) (lt_add_one _)
            have h2 := hT' Q0 hQ0
            have h3 := hv Q0 hQ0
            have h4 : (f Q0 + 1 - (v - G' Q0)) * τ < 0 := by linarith
            exact neg_of_mul_neg_right h4 (by linarith)
          have hO2 : ∀ P, (u - φ (P, 0)) / τ ≤ f P := fun P =>
            le_of_forall_gt (fun t ht => (div_lt_iff_of_neg hτneg).2
              (lt_sub_iff_add_lt'.2 (hO' P t ht)))
          have hT2 : ∀ Q ∈ C, v - G' Q ≤ (u - φ (Q, 0)) / τ := fun Q hQ =>
            (le_div_iff_of_neg hτneg).2 (sub_le_iff_le_add'.2 (hT' Q hQ))
          have hdec : ∀ P : A × S → ℝ, φ (P, 0) = ∑ j, P j * φ ((fun i => if j = i then (1:ℝ) else 0), 0) := by
            intro P
            have := LinearMap.pi_apply_eq_sum_univ
              ((φ.comp (ContinuousLinearMap.inl ℝ (A × S → ℝ) ℝ)).toLinearMap) P
            simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
              ContinuousLinearMap.coe_coe, ContinuousLinearMap.inl_apply, smul_eq_mul] at this
            exact this
          have hℓ : ∀ P : A × S → ℝ, u / τ + ∑ j, -φ ((fun i => if j = i then (1:ℝ) else 0), 0) / τ * P j
              = (u - φ (P, 0)) / τ := by
            intro P
            rw [hdec P, sub_div, sub_eq_add_neg, Finset.sum_div, ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
          refine ⟨fun j => -φ ((fun i => if j = i then (1:ℝ) else 0), 0) / τ, u / τ, ?_, ?_⟩
          · intro P
            rw [hℓ P]
            exact hO2 P
          · intro P hP
            rw [hℓ P]
            exact sub_le_iff_le_add'.1 (hT2 P hP)
        intro k
        induction k with
        | zero =>
          intro f C _ _ _ G _ v hv
          refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun P hP => ?_⟩
          have := hv P hP
          rw [Fin.sum_univ_zero] at this ⊢
          exact this
        | succ k ih =>
          intro f C hf hC hCne G hG v hv
          have hsum : ConvexOn ℝ C (fun P => ∑ i : Fin k, f i.succ P) := by
            refine ⟨hC, fun x hx y hy a b ha hb hab => ?_⟩
            simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun i _ =>
              (hf i.succ).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab)
          obtain ⟨y0, c0, hy0, hv0⟩ := two (f 0) C (fun P => G P + ∑ i : Fin k, f i.succ P) v (hf 0)
            hCne (hG.add hsum) (by
              intro P hP
              have := hv P hP
              rw [Fin.sum_univ_succ] at this
              linarith)
          have haff : ConvexOn ℝ C (fun P : A × S → ℝ => c0 + ∑ j, y0 j * P j) := by
            refine ⟨hC, fun x hx y hy a b ha hb hab => le_of_eq ?_⟩
            simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_add, Finset.sum_add_distrib]
            have e1 : ∀ j, y0 j * (a * x j) = a * (y0 j * x j) := fun j => by ring
            have e2 : ∀ j, y0 j * (b * y j) = b * (y0 j * y j) := fun j => by ring
            simp only [e1, e2, ← Finset.mul_sum]
            linear_combination (-c0) * hab
          obtain ⟨y', c', hy', hv'⟩ := ih (fun i => f i.succ) C (fun i => hf i.succ) hC hCne
            (fun P => G P + (c0 + ∑ j, y0 j * P j)) (hG.add haff) v (by
              intro P hP
              have := hv0 P hP
              linarith)
          refine ⟨Fin.cons y0 y', Fin.cons c0 c', ?_, ?_⟩
          · intro i P
            refine Fin.cases ?_ (fun i => ?_) i
            · exact hy0 P
            · exact hy' i P
          · intro P hP
            rw [Fin.sum_univ_succ]
            show v ≤ G P + ((c0 + ∑ j, y0 j * P j) + ∑ i : Fin k, (c' i + ∑ j, y' i j * P j))
            rw [← add_assoc]
            exact hv' P hP
      have hSD : ∀ x : S → ℝ, (∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s) →
          ∃ v ∈ feasible64 M b m g, v.1 = x := by
        clear hCC hW
        intro x hx
        have hxpos : ∀ s', 0 < x s' := fun s' => lt_of_lt_of_le one_pos (hx s').1
        have hγ : 0 < M.γ := M.γ_pos
        have hconvΔ : Convex ℝ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} := by
          intro P hP Q hQ a b ha hb hab i
          exact convex_stdSimplex ℝ S (hP i) (hQ i) ha hb hab
        have key : ∀ s, ∃ (ξ : Fin m → ℝ) (α : A → ℝ) (yi : Fin m → A → S → ℝ) (u : A → ℝ)
            (z : A → S → ℝ) (w : A → ℝ),
            (∀ a s', w a ≤ (∑ i, yi i) a s' + M.omega b s a * z a s') ∧
            (((x s : ℝ) : EReal) ≤
              -(∑ i, persp (conj (fun q : A × S → ℝ => ((g s i (Function.curry q) : ℝ) : EReal)))
                  (ξ i) (Function.uncurry (yi i))) +
                ((∑ a, (w a + M.omega b s a *
                  ((1 - M.γ) / M.γ * u a + (1 + Real.log M.γ) / M.γ * α a)) : ℝ) : EReal)) ∧
            (∀ a s', (x s', α a, z a s') ∈ Kexp) ∧
            (∀ a, ((1 : ℝ), α a, u a) ∈ Kexp) ∧
            (∀ i, 0 ≤ ξ i) ∧ (∀ a, 0 ≤ α a) := by
          intro s
          have hωpos : ∀ a, 0 < M.omega b s a := by
            intro a; simp only [SRMDP.omega, expB]
            have : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
            positivity
          obtain ⟨F, hF⟩ : ∃ F : (A → S → ℝ) → ℝ, ∀ P, F P =
              ∑ a, M.omega b s a * Real.exp (M.γ * ∑ s', P a s' * Real.log (x s')) := ⟨_, fun P => rfl⟩
          have hFeq : ∀ P, (∑ a, M.omega b s a * ∏ s', x s' ^ (M.γ * P a s')) = F P := by
            intro P; rw [hF]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Real.exp_sum]
            congr 1; refine Finset.prod_congr rfl fun s' _ => ?_
            rw [Real.rpow_def_of_pos (hxpos s')]; congr 1; ring
          have hFcont : Continuous F := by
            rw [show F = fun P => ∑ a, M.omega b s a * Real.exp (M.γ * ∑ s', P a s' * Real.log (x s'))
              from funext hF]
            fun_prop
          obtain ⟨P0, hP0U, hP0min⟩ :=
            (M.U_compact s).exists_isMinOn (M.U_nonempty s) hFcont.continuousOn
          have hP0Δ : ∀ a, P0 a ∈ stdSimplex ℝ S := M.U_subset s hP0U
          have hxF : x s ≤ F P0 := by
            refine (hx s).2.trans ?_
            show sInf ((fun P : A → S → ℝ => ∑ a, M.omega b s a * ∏ s', x s' ^ (M.γ * P a s')) '' M.U s)
              ≤ F P0
            rw [← hFeq P0]
            apply csInf_le
            · refine ⟨0, ?_⟩
              rintro _ ⟨P, _, rfl⟩
              beta_reduce
              rw [hFeq, hF]
              exact Finset.sum_nonneg fun a _ => (mul_pos (hωpos a) (Real.exp_pos _)).le
            · exact Set.mem_image_of_mem _ hP0U
          obtain ⟨κ, hκ⟩ : ∃ κ : A → ℝ, ∀ a, κ a = M.γ * ∑ s', P0 a s' * Real.log (x s') :=
            ⟨_, fun a => rfl⟩
          obtain ⟨Φ, hΦ⟩ : ∃ Φ : (A → S → ℝ) → ℝ, ∀ P, Φ P =
              ∑ a, M.omega b s a * Real.exp (κ a) * (M.γ * ∑ s', P a s' * Real.log (x s')) :=
            ⟨_, fun P => rfl⟩
          have hFO : ∀ P ∈ M.U s, Φ P0 ≤ Φ P := by
            intro P hP
            obtain ⟨δ, hδ⟩ : ∃ δ : A → ℝ, ∀ a,
                δ a = M.γ * ∑ s', (P a s' - P0 a s') * Real.log (x s') := ⟨_, fun a => rfl⟩
            have hφ : ∀ t : ℝ, F (P0 + t • (P - P0)) =
                ∑ a, M.omega b s a * Real.exp (κ a + t * δ a) := by
              intro t; rw [hF]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [hκ, hδ]; congr 2
              simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s' _ => ?_
              ring
            have hmin : IsLocalMinOn (fun t : ℝ => ∑ a, M.omega b s a * Real.exp (κ a + t * δ a))
                (Set.Icc 0 1) 0 := by
              apply IsMinOn.localize
              rw [isMinOn_iff]
              intro t ht
              rw [← hφ, ← hφ]
              simp only [zero_smul, add_zero]
              exact isMinOn_iff.mp hP0min _ ((M.U_convex s).add_smul_sub_mem hP0U hP ht)
            have hd : HasDerivAt (fun t : ℝ => ∑ a, M.omega b s a * Real.exp (κ a + t * δ a))
                (∑ a, M.omega b s a * (Real.exp (κ a + 0 * δ a) * δ a)) 0 := by
              apply HasDerivAt.fun_sum
              intro a _
              apply HasDerivAt.const_mul
              apply HasDerivAt.exp
              simpa using ((hasDerivAt_id (0:ℝ)).mul_const (δ a)).const_add (κ a)
            have h0 : 0 ≤ ∑ a, M.omega b s a * (Real.exp (κ a + 0 * δ a) * δ a) := by
              have := hmin.hasFDerivWithinAt_nonneg (hd.hasFDerivAt.hasFDerivWithinAt) (y := 1) ?_
              · simpa using this
              · apply mem_posTangentConeAt_of_segment_subset
                rw [segment_eq_Icc (by norm_num)]
                simp
            have hdiff : Φ P - Φ P0 = ∑ a, M.omega b s a * (Real.exp (κ a + 0 * δ a) * δ a) := by
              rw [hΦ, hΦ, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hδ, zero_mul, add_zero]
              rw [show ∑ s', (P a s' - P0 a s') * Real.log (x s') =
                  ∑ s', P a s' * Real.log (x s') - ∑ s', P0 a s' * Real.log (x s') by
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s' _ => ?_; ring]
              ring
            linarith
          have hΦconv : ConvexOn ℝ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S} Φ := by
            refine ⟨hconvΔ, fun P _ Q _ a' b' _ _ _ => le_of_eq ?_⟩
            rw [hΦ, hΦ, hΦ, smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
              mul_assoc, ← Finset.mul_sum]
            ring
          obtain ⟨Pb, hPbint, hPbslater⟩ := hg.2.2 s
          obtain ⟨hPbΔ, hPbline⟩ := hRel Pb hPbint
          obtain ⟨ξ, hξ0, hξ⟩ := hLag m (g s) _ Pb hconvΔ hPbΔ hPbline (hg.1 s) hPbslater Φ hΦconv
            (Φ P0) (fun P hP hgP => hFO P (by rw [hg.2.1 s]; exact ⟨hP, hgP⟩))
          have hfconv : ∀ i, ConvexOn ℝ Set.univ (fun q : A × S → ℝ => ξ i * g s i (Function.curry q)) := by
            intro i
            refine ⟨convex_univ, fun p _ q _ a' b' ha hb hab => ?_⟩
            have h := (hg.1 s i).2 (Set.mem_univ (Function.curry p)) (Set.mem_univ (Function.curry q))
              ha hb hab
            have hc : Function.curry (a' • p + b' • q) = a' • Function.curry p + b' • Function.curry q := rfl
            simp only [smul_eq_mul] at h ⊢
            rw [hc]
            have := mul_le_mul_of_nonneg_left h (hξ0 i)
            linarith
          have hC'conv : Convex ℝ {q : A × S → ℝ | Function.curry q ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S}} := by
            intro p hp q hq a b ha hb hab
            exact hconvΔ hp hq ha hb hab
          have hGconv : ConvexOn ℝ {q : A × S → ℝ | Function.curry q ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S}} (fun q => Φ (Function.curry q)) :=
            ⟨hC'conv, fun p hp q hq a b ha hb hab => hΦconv.2 hp hq ha hb hab⟩
          obtain ⟨yv, cc, hyv, hsand⟩ := hSand m (fun i q => ξ i * g s i (Function.curry q))
            {q : A × S → ℝ | Function.curry q ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S}}
            hfconv hC'conv ⟨Function.uncurry P0, by simpa using hP0Δ⟩ (fun q => Φ (Function.curry q))
            hGconv (Φ P0) (fun q hq => hξ _ hq)
          have hS : Nonempty S := by
            by_contra h
            rw [not_nonempty_iff] at h
            have := (hP0Δ (Classical.arbitrary A)).2
            simp at this
          obtain ⟨α, hα⟩ : ∃ α : A → ℝ, ∀ a, α a = M.γ * Real.exp (κ a) := ⟨_, fun a => rfl⟩
          have hαpos : ∀ a, 0 < α a := fun a => by rw [hα]; positivity
          obtain ⟨z, hz⟩ : ∃ z : A → S → ℝ, ∀ a s', z a s' = α a * Real.log (x s' / α a) :=
            ⟨_, fun a s' => rfl⟩
          obtain ⟨u, hu⟩ : ∃ u : A → ℝ, ∀ a, u a = α a * Real.log (1 / α a) := ⟨_, fun a => rfl⟩
          obtain ⟨w, hw⟩ : ∃ w : A → ℝ, ∀ a, w a = Finset.univ.inf' Finset.univ_nonempty
              (fun s' => (∑ i, Function.curry (yv i)) a s' + M.omega b s a * z a s') :=
            ⟨_, fun a => rfl⟩
          refine ⟨ξ, α, fun i => Function.curry (yv i), u, z, w, ?_, ?_, ?_, ?_, hξ0,
            fun a => (hαpos a).le⟩
          · intro a s'
            rw [hw]
            exact Finset.inf'_le _ (Finset.mem_univ s')
          · have hpersp : ∀ i, persp (conj (fun q : A × S → ℝ => ((g s i (Function.curry q) : ℝ) : EReal)))
                (ξ i) (Function.uncurry (Function.curry (yv i))) ≤ ((-cc i : ℝ) : EReal) := by
              intro i
              rw [Function.uncurry_curry]
              unfold persp
              split_ifs with hpos
              · have hconj : conj (fun q : A × S → ℝ => ((g s i (Function.curry q) : ℝ) : EReal))
                    ((ξ i)⁻¹ • yv i) ≤ ((-cc i / ξ i : ℝ) : EReal) := by
                  unfold conj
                  refine iSup_le fun p => ?_
                  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
                  have h1 := hyv i p
                  simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
                  rw [le_div_iff₀ hpos]
                  have h2 : ∑ j, (ξ i)⁻¹ * yv i j * p j = (ξ i)⁻¹ * ∑ j, yv i j * p j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
                  rw [h2]
                  have h3 : ((ξ i)⁻¹ * ∑ j, yv i j * p j - g s i (Function.curry p)) * ξ i =
                      ∑ j, yv i j * p j - ξ i * g s i (Function.curry p) := by
                    field_simp
                  rw [h3]
                  linarith
                generalize conj (fun q : A × S → ℝ => ((g s i (Function.curry q) : ℝ) : EReal))
                    ((ξ i)⁻¹ • yv i) = K at hconj
                induction K using EReal.rec with
                | bot => rw [EReal.coe_mul_bot_of_pos hpos]; exact bot_le
                | coe r =>
                  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
                  rw [EReal.coe_le_coe_iff, le_div_iff₀ hpos] at hconj
                  linarith
                | top => exact absurd hconj (by simp)
              · have hξz : ξ i = 0 := le_antisymm (not_lt.mp hpos) (hξ0 i)
                have hle : ∀ q : A × S → ℝ, cc i + ∑ j, yv i j * q j ≤ 0 := fun q => by
                  simpa [hξz] using hyv i q
                have hc : cc i ≤ 0 := by simpa using hle 0
                have hN : ∑ j, yv i j * yv i j = 0 := by
                  by_contra hne
                  have hNpos : 0 < ∑ j, yv i j * yv i j :=
                    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg _) (Ne.symm hne)
                  have h1 := hle (((|cc i| + 1) / ∑ j, yv i j * yv i j) • yv i)
                  simp only [Pi.smul_apply, smul_eq_mul] at h1
                  rw [show (∑ j, yv i j * ((|cc i| + 1) / (∑ j, yv i j * yv i j) * yv i j)) =
                      (|cc i| + 1) / (∑ j, yv i j * yv i j) * ∑ j, yv i j * yv i j by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring,
                    div_mul_cancel₀ _ hNpos.ne'] at h1
                  linarith [neg_abs_le (cc i)]
                have hy0 : ∀ j, yv i j = 0 := fun j => mul_self_eq_zero.mp
                  ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mp hN j
                    (Finset.mem_univ j))
                refine iSup₂_le fun p _ => ?_
                simp only [hy0, mul_zero, Finset.sum_const_zero]
                exact_mod_cast (by linarith : (0:ℝ) ≤ -cc i)
            have hcast : ∀ f : Fin m → ℝ, ((∑ i, f i : ℝ) : EReal) = ∑ i, ((f i : ℝ) : EReal) := by
              intro f
              exact map_sum (AddMonoidHom.mk ⟨fun r : ℝ => (r : EReal), EReal.coe_zero⟩ EReal.coe_add)
                f Finset.univ
            have hsum : (∑ i, persp (conj (fun q : A × S → ℝ => ((g s i (Function.curry q) : ℝ) : EReal)))
                (ξ i) (Function.uncurry (Function.curry (yv i)))) ≤ ((∑ i, -cc i : ℝ) : EReal) := by
              rw [hcast]
              exact Finset.sum_le_sum fun i _ => hpersp i
            beta_reduce
            refine le_trans ?_ (add_le_add (EReal.neg_le_neg_iff.mpr hsum) le_rfl)
            rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
            classical
            choose sa hsa using fun a => Finset.exists_min_image Finset.univ
              (fun s' => (∑ i, Function.curry (yv i)) a s' + M.omega b s a * z a s') Finset.univ_nonempty
            have hY : ∀ a s', (∑ i, Function.curry (yv i)) a s' = ∑ i, yv i (a, s') := by
              intro a s'; simp [Finset.sum_apply, Function.curry]
            have hwle : ∀ a, (∑ i, yv i (a, sa a)) + M.omega b s a * z a (sa a) ≤ w a := by
              intro a; rw [hw, ← hY]; exact Finset.le_inf' _ _ fun s' hs' => (hsa a).2 s' hs'
            have hper : ∀ a, (∑ i, yv i (a, sa a)) +
                M.omega b s a * Real.exp (κ a) * (M.γ * Real.log (x (sa a))) +
                M.omega b s a * Real.exp (κ a) * (1 - κ a) ≤
                w a + M.omega b s a * ((1 - M.γ) / M.γ * u a + (1 + Real.log M.γ) / M.γ * α a) := by
              intro a
              have hlogα : Real.log (α a) = Real.log M.γ + κ a := by
                rw [hα, Real.log_mul hγ.ne' (Real.exp_pos _).ne', Real.log_exp]
              have h1 : z a (sa a) = α a * (Real.log (x (sa a)) - Real.log M.γ - κ a) := by
                rw [hz, Real.log_div (hxpos _).ne' (hαpos a).ne', hlogα]; ring
              have h2 : u a = -(α a * (Real.log M.γ + κ a)) := by
                rw [hu, one_div, Real.log_inv, hlogα]; ring
              have h3 := hwle a
              rw [h1] at h3
              rw [h2]
              rw [hα] at h3 ⊢
              have h4 : M.omega b s a * ((1 - M.γ) / M.γ * -(M.γ * Real.exp (κ a) * (Real.log M.γ + κ a)) +
                  (1 + Real.log M.γ) / M.γ * (M.γ * Real.exp (κ a))) =
                  M.omega b s a * Real.exp (κ a) * (-(1 - M.γ) * (Real.log M.γ + κ a) + (1 + Real.log M.γ)) := by
                field_simp
              rw [h4]
              linear_combination h3
            have hq : (fun j : A × S => if j.2 = sa j.1 then (1:ℝ) else 0) ∈
                {q : A × S → ℝ | Function.curry q ∈ {P : A → S → ℝ | ∀ a, P a ∈ stdSimplex ℝ S}} := by
              intro a
              refine ⟨fun s' => ?_, ?_⟩
              · simp only [Function.curry]; split_ifs <;> norm_num
              · simp [Function.curry]
            have h5 := hsand _ hq
            have hΦq : Φ (Function.curry (fun j : A × S => if j.2 = sa j.1 then (1:ℝ) else 0)) =
                ∑ a, M.omega b s a * Real.exp (κ a) * (M.γ * Real.log (x (sa a))) := by
              rw [hΦ]; refine Finset.sum_congr rfl fun a _ => ?_
              simp [Function.curry]
            have hyq : ∀ i, ∑ j, yv i j * (if j.2 = sa j.1 then (1:ℝ) else 0) = ∑ a, yv i (a, sa a) := by
              intro i; rw [Fintype.sum_prod_type]; simp
            have hΦ0 : Φ P0 = ∑ a, M.omega b s a * Real.exp (κ a) * κ a := by
              rw [hΦ]; exact Finset.sum_congr rfl fun a _ => by rw [hκ]
            have hF0 : F P0 = ∑ a, M.omega b s a * Real.exp (κ a) := by
              rw [hF]; exact Finset.sum_congr rfl fun a _ => by rw [hκ]
            rw [hΦq] at h5
            simp only [hyq, Finset.sum_add_distrib] at h5
            have hcomm : ∑ i, ∑ a, yv i (a, sa a) = ∑ a, ∑ i, yv i (a, sa a) := Finset.sum_comm
            have hsumper := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hper a
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsumper
            have hsplit : ∑ a, M.omega b s a * Real.exp (κ a) * (1 - κ a) =
                ∑ a, M.omega b s a * Real.exp (κ a) - ∑ a, M.omega b s a * Real.exp (κ a) * κ a := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
            rw [Finset.sum_neg_distrib]
            linarith
          · intro a s'
            exact Or.inl ⟨hxpos s', hαpos a, (hz a s').le⟩
          · intro a
            exact Or.inl ⟨one_pos, hαpos a, (hu a).le⟩
        choose ξ α yi u z w h1 h2 h3 h4 h5 h6 using key
        exact ⟨(x, ξ, α, fun s => ∑ i, yi s i, yi, u, z, w),
          ⟨h1, h2, h3, h4, fun s => rfl, fun s => (hx s).1, h5, h6⟩, rfl⟩
      clear hRel hLag hSand
      refine ⟨?_, hCC.1, hCC.2⟩
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨v, ⟨hv, hopt⟩, rfl⟩
        refine ⟨hW v hv, fun x' hx' => ?_⟩
        obtain ⟨v', hv', hx'eq⟩ := hSD x' hx'
        have := hopt v' hv'
        rw [hx'eq] at this
        exact this
      · rintro ⟨hx, hopt⟩
        obtain ⟨v, hv, rfl⟩ := hSD x hx
        exact ⟨v, ⟨hv, fun v' hv' => hopt _ (hW v' hv')⟩, rfl⟩
