-- Prove2me | solution 1 for GamblersFallacy.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:33:59.506854+00:00
-- url     : https://prove2.me/submissions/f6a49146-a155-4516-b91b-75a397fac048

import Mathlib
import Definitions.hex_36.hex_65.Def_GamblersFallacy_Supplement_RenewalLaw
import Definitions.hex_52.hex_a9.Def_GamblersFallacy_Supplement_EventEstimate

open GamblersFallacy
open GamblersFallacy.Supplement

/-- **Theorem 1 (corrected: `n > ℓ`, `P[E_kℓ(0)] < 1`) — the finite-horizon estimate of
`E_kℓ` is biased downwards.**
S. Bi, L. He, C.-P. Teo, *Taming the Long Tail: The Gambler's Fallacy in Intermittent Demand
Management*, MSOM (2023), doi:10.1287/msom.2023.1217, Theorem 1, p.12: "For any general Markov
chain starting at state "1", over a finite horizon n, we have
E[p̂_{E_kℓ}(n)] := E[Σ_{i=0}^{n−ℓ} B_n(i)χ(E_kℓ(i)) / Σ_{i=0}^{n−ℓ} B_n(i)] < P[χ(E_kℓ(0)) = 1],
∀n."

For an inter-arrival law with `p_j > 0` for `j = 1, …, J` and `k ≤ ℓ`:
1. `E[p̂_{E_kℓ}(n)] ≤ P[E_kℓ(0)]` for every horizon `n ≥ ℓ`;
2. `E[p̂_{E_kℓ}(n)] < P[E_kℓ(0)]` for every `n > ℓ` whenever `P[E_kℓ(0)] < 1`.

**Correction.** At `n = ℓ` the sums have the single term `i = 0`, so `p̂ = χ(E_kℓ(0))` and the two
sides are equal; if `P[E_kℓ(0)] = 1` (e.g. `k = 1 ≤ J ≤ ℓ`) then `p̂ = 1` on every path and the
two sides are equal. Strictness is stated off these cases; part 1 covers them.

**Formalization Note.** The chain is the renewal law `L.renewalWeight` of §3.1; expectations are
finite sums over the `2ⁿ` arrival patterns; `ℓ ≤ n` is the source's range `k ≤ ℓ ≤ n − t`
at `t = 0`. The count `k = 0` (the sure event) is allowed: both sides are then `1`. -/
theorem solution (L : InterArrivalLaw) (hpos : ∀ j ∈ Finset.Icc 1 L.J, 0 < L.p j)
    (k l : ℕ) (hkl : k ≤ l) :
    (∀ n : ℕ, l ≤ n → expectedEventEstimate L n k l ≤ eventProb L k l) ∧
    (∀ n : ℕ, l < n → eventProb L k l < 1 →
      expectedEventEstimate L n k l < eventProb L k l) := by
        have hsplit : ∀ (m : ℕ) (F : (Fin (m+1) → Bool) → ℝ),
            ∑ β, F β = ∑ β : Fin m → Bool, F (Fin.cons true β) + ∑ β : Fin m → Bool, F (Fin.cons false β) := by
          intro m F
          rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
          rfl
        have harr : ∀ (m : ℕ) (b : Bool) (β : Fin m → Bool) (u : ℕ),
            GamblersFallacy.arrival (Fin.cons b β : Fin (m+1) → Bool) (u+1) = if u = 0 then b else GamblersFallacy.arrival β u := by
          intro m b β u
          rcases u with _ | u
          · simp [GamblersFallacy.arrival]
          · simp only [GamblersFallacy.arrival]
            by_cases h : u + 1 + 1 ≤ m + 1
            · have h' : u + 1 ≤ m := by omega
              simp [h, h']
              have : (⟨u + 1, by omega⟩ : Fin (m+1)) = Fin.succ ⟨u, by omega⟩ := rfl
              rw [this, Fin.cons_succ]
            · have h' : ¬ u + 1 ≤ m := by omega
              simp [h, h']
        have hcnt : ∀ {n : ℕ} (ω : Fin n → Bool) (a b : ℕ),
            arrivalsIn ω a b = ∑ s ∈ Finset.range (b - a), if GamblersFallacy.arrival ω (a+1+s) = true then 1 else 0 := by
          intro n ω a b
          unfold arrivalsIn
          have hI : Finset.Ioc a b = Finset.Ico (a+1) (b+1) := by ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
          rw [Finset.card_filter, hI, Finset.sum_Ico_eq_sum_range, show b + 1 - (a+1) = b - a by omega]
        obtain ⟨Pr, hPr⟩ : ∃ Pr : (ℕ → Bool) → ℕ → ℝ, ∀ D n, Pr D n =
            ∏ t ∈ (Finset.Icc 1 n).filter (fun t => D t = true),
              L.p (t - Nat.findGreatest (fun s => D s = true) (t - 1)) := ⟨_, fun _ _ => rfl⟩
        obtain ⟨G, hG⟩ : ∃ G : (ℕ → Bool) → ℕ → ℝ, ∀ D n, G D n =
            Pr D n * L.tail (n - Nat.findGreatest (fun s => D s = true) n) := ⟨_, fun _ _ => rfl⟩
        have hPr0 : ∀ D, Pr D 0 = 1 := by intro D; rw [hPr]; simp
        have hPrs : ∀ D n, Pr D (n+1) = Pr D n * (if D (n+1) = true then
            L.p (n + 1 - Nat.findGreatest (fun s => D s = true) n) else 1) := by
          intro D n
          rw [hPr, hPr, Finset.prod_filter, Finset.prod_filter, Finset.prod_Icc_succ_top (by omega)]
          simp
        have hshift : ∀ (D D' : ℕ → Bool) (s : ℕ), 0 < s → D' 0 = true →
            (∀ t, 0 < t → t < s → D t = false) → (∀ u, D (s+u) = D' u) →
            ∀ m, G D (s+m) = L.p s * G D' m := by
          intro D D' s hs hD'0 hlow hup
          have hlast : ∀ m, Nat.findGreatest (fun t => D t = true) (s+m) =
              s + Nat.findGreatest (fun t => D' t = true) m := by
            intro m
            induction m with
            | zero =>
              simp only [add_zero, Nat.findGreatest_zero]
              apply Nat.findGreatest_eq
              have := hup 0; simp only [add_zero] at this; rw [this, hD'0]
            | succ m ih =>
              have hu := hup (m+1); rw [show s + (m+1) = s + m + 1 by omega] at hu
              rw [← add_assoc, Nat.findGreatest_succ, Nat.findGreatest_succ, hu, ih]
              split_ifs <;> omega
          have hpr : ∀ m, Pr D (s+m) = L.p s * Pr D' m := by
            intro m
            induction m with
            | zero =>
              obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
              rw [add_zero, hPrs, hPr0, mul_one]
              have h1 : Pr D s' = 1 := by
                rw [hPr]
                apply Finset.prod_eq_one
                intro t ht
                simp only [Finset.mem_filter, Finset.mem_Icc] at ht
                have := hlow t (by omega) (by omega)
                rw [this] at ht; simp at ht
              have h2 : Nat.findGreatest (fun t => D t = true) s' = 0 := by
                rw [Nat.findGreatest_eq_zero_iff]
                intro t ht1 ht2
                rw [hlow t ht1 (by omega)]; simp
              have h3 : D (s'+1) = true := by
                have := hup 0; simp only [add_zero] at this; rw [this, hD'0]
              rw [h1, h2, if_pos h3, one_mul, Nat.sub_zero]
            | succ m ih =>
              have hu := hup (m+1); rw [show s + (m+1) = s + m + 1 by omega] at hu
              rw [← add_assoc, hPrs, hPrs, ih, hu, hlast]
              split_ifs
              · rw [show s + m + 1 - (s + Nat.findGreatest (fun t => D' t = true) m) =
                    m + 1 - Nat.findGreatest (fun t => D' t = true) m by omega]
                ring
              · ring
          intro m
          rw [hG, hG, hpr, hlast, mul_assoc]
          congr 3
          omega
        obtain ⟨V, hV⟩ : ∃ V : ℕ → (m : ℕ) → (Fin m → Bool) → ℝ, ∀ a m β, V a m β =
            G (fun t => decide (t = 0) || (decide (a < t) && GamblersFallacy.arrival β (t - a))) (a + m) :=
          ⟨_, fun _ _ _ => rfl⟩
        have hW0 : ∀ a (β : Fin 0 → Bool), V a 0 β = L.tail a := by
          intro a β
          rw [hV, hG]
          have h1 : ∀ t, 0 < t → (decide (t = 0) || (decide (a < t) && GamblersFallacy.arrival β (t - a))) = false := by
            intro t ht
            have : GamblersFallacy.arrival β (t - a) = false ∨ ¬ a < t := by
              by_cases h : a < t
              · left; unfold GamblersFallacy.arrival; split_ifs <;> first | omega | rfl
              · right; exact h
            rcases this with h | h
            · simp [h, show t ≠ 0 by omega]
            · simp [h, show t ≠ 0 by omega]
          have h2 : Pr (fun t => decide (t = 0) || (decide (a < t) && GamblersFallacy.arrival β (t - a))) (a+0) = 1 := by
            rw [hPr]
            apply Finset.prod_eq_one
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_Icc] at ht
            rw [h1 t (by omega)] at ht; simp at ht
          have h3 : Nat.findGreatest (fun t => (decide (t = 0) || (decide (a < t) && GamblersFallacy.arrival β (t - a))) = true) (a+0) = 0 := by
            rw [Nat.findGreatest_eq_zero_iff]
            intro t ht1 _
            rw [h1 t ht1]; simp
          rw [h2, h3, one_mul]; simp
        have hWf : ∀ a m (β : Fin m → Bool), V a (m+1) (Fin.cons false β) = V (a+1) m β := by
          intro a m β
          rw [hV, hV, show a + (m+1) = a + 1 + m by omega]
          congr 1
          funext t
          by_cases h0 : t = 0
          · simp [h0]
          by_cases h1 : t = a + 1
          · subst h1; simp [harr]
          by_cases h2 : a + 1 < t
          · have : t - a = (t - (a+1)) + 1 := by omega
            rw [this, harr]
            simp [h0, h2, show a < t by omega, show t - (a+1) ≠ 0 by omega]
          · simp [h0, h2, show ¬ a < t by omega]
        have hWt : ∀ a m (β : Fin m → Bool), V a (m+1) (Fin.cons true β) = L.p (a+1) * V 0 m β := by
          intro a m β
          rw [hV, hV, show a + (m+1) = (a + 1) + m by omega, zero_add]
          apply hshift _ _ _ (by omega)
          · simp
          · intro t ht1 ht2; simp [show t ≠ 0 by omega, show ¬ a < t by omega]
          · intro u
            rw [show a + 1 + u - a = u + 1 by omega, harr]
            rcases u with _ | u
            · simp [GamblersFallacy.arrival]
            · simp [show a < a + 1 + (u+1) by omega]
        have hbridge : ∀ m (β : Fin m → Bool), V 0 m β = L.renewalWeight β := by
          intro m β
          rw [hV, hG, zero_add, InterArrivalLaw.renewalWeight, hPr]
          have : ∀ t, (decide (t = 0) || (decide (0 < t) && GamblersFallacy.arrival β (t - 0))) =
              GamblersFallacy.arrival β t := by
            intro t
            rcases t with _ | t
            · simp [GamblersFallacy.arrival]
            · simp
          simp only [this]
          rfl
        have htail0 : L.tail 0 = 1 := by
          rw [InterArrivalLaw.tail, ← L.sum_eq_one]
          congr 1
        have htails : ∀ a, L.tail a = L.p (a+1) + L.tail (a+1) := by
          intro a
          unfold InterArrivalLaw.tail
          by_cases h : a < L.J
          · rw [← Finset.sum_Ioc_consecutive _ (show a ≤ a + 1 by omega) (show a + 1 ≤ L.J by omega)]
            simp
          · rw [Finset.Ioc_eq_empty (by omega), Finset.Ioc_eq_empty (by omega),
              L.eq_zero_of_not_mem (a+1) (by simp; omega)]
            simp
        have htailnn : ∀ a, 0 ≤ L.tail a := fun a => Finset.sum_nonneg (fun j _ => L.nonneg j)
        have hcons : ∀ m (β : Fin (m+1) → Bool), β = Fin.cons (β 0) (Fin.tail β) := fun m β =>
          (Fin.cons_self_tail β).symm
        have hVnn : ∀ m a β, 0 ≤ V a m β := by
          intro m
          induction m with
          | zero => intro a β; rw [hW0]; exact htailnn a
          | succ m ih =>
            intro a β
            rw [hcons m β]
            cases β 0
            · rw [hWf]; exact ih _ _
            · rw [hWt]; exact mul_nonneg (L.nonneg _) (ih _ _)
        have hmass : ∀ m a, ∑ β, V a m β = L.tail a := by
          intro m
          induction m with
          | zero => intro a; simp [hW0]
          | succ m ih =>
            intro a
            rw [hsplit]
            simp only [hWt, hWf, ← Finset.mul_sum, ih, htail0]
            rw [htails a]; ring
        have hA : ∀ m b (β : Fin m → Bool) i l, arrivalsIn (Fin.cons b β : Fin (m+1) → Bool) (i+1) (i+1+l)
            = arrivalsIn β i (i+l) := by
          intro m b β i l
          rw [hcnt, hcnt, show i + 1 + l - (i+1) = l by omega, show i + l - i = l by omega]
          apply Finset.sum_congr rfl
          intro x _
          rw [show i + 1 + 1 + x = (i + 1 + x) + 1 by omega, harr, if_neg (show i + 1 + x ≠ 0 by omega)]
        have hA0 : ∀ m b (β : Fin m → Bool) l, arrivalsIn (Fin.cons b β : Fin (m+1) → Bool) 0 (l+1)
            = (if b = true then 1 else 0) + arrivalsIn β 0 l := by
          intro m b β l
          rw [hcnt, hcnt, Nat.sub_zero, Nat.sub_zero, Finset.sum_range_succ']
          have e1 : ∀ x ∈ Finset.range l, (if GamblersFallacy.arrival (Fin.cons b β : Fin (m+1) → Bool) (0 + 1 + (x + 1)) = true then 1 else 0)
              = (if GamblersFallacy.arrival β (0+1+x) = true then 1 else 0) := by
            intro x _
            rw [show 0+1+(x+1) = (0+1+x)+1 by omega, harr, if_neg (show 0+1+x ≠ 0 by omega)]
          rw [Finset.sum_congr rfl e1]
          have e2 : GamblersFallacy.arrival (Fin.cons b β : Fin (m+1) → Bool) (0+1+0) = b := by
            rw [show 0+1+0 = 0+1 from rfl, harr]; simp
          rw [e2, add_comm]
        have hAz : ∀ m (β : Fin m → Bool), arrivalsIn β 0 0 = 0 := by intro m β; simp [arrivalsIn]
        have hAmono : ∀ m (β : Fin m → Bool) l, arrivalsIn β 0 l ≤ arrivalsIn β 0 (l+1) := by
          intro m β l
          unfold arrivalsIn
          apply Finset.card_le_card
          intro x hx; simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢; exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
        have hsplit2 : ∀ m a l r (Φ : ℕ → ℕ → ℝ),
            ∑ β : Fin (m+1) → Bool, V a (m+1) β * Φ (arrivalsIn β 0 (l+1)) (arrivalsIn β 0 (r+1)) =
            L.p (a+1) * ∑ β : Fin m → Bool, V 0 m β * Φ (1 + arrivalsIn β 0 l) (1 + arrivalsIn β 0 r) +
            ∑ β : Fin m → Bool, V (a+1) m β * Φ (arrivalsIn β 0 l) (arrivalsIn β 0 r) := by
          intro m a l r Φ
          rw [hsplit]
          simp only [hWt, hWf, hA0, if_true, Finset.mul_sum, mul_assoc]
          simp
        have hmarg : ∀ m a Lc (Φ : ℕ → ℝ), Lc ≤ m →
            ∑ β : Fin (m+1) → Bool, V a (m+1) β * Φ (arrivalsIn β 0 Lc) =
            ∑ β : Fin m → Bool, V a m β * Φ (arrivalsIn β 0 Lc) := by
          intro m
          induction m with
          | zero =>
            intro a Lc Φ hL
            obtain rfl : Lc = 0 := by omega
            simp only [hAz, ← Finset.sum_mul, hmass]
          | succ m ih =>
            intro a Lc Φ hL
            rcases Lc with _ | Lc
            · simp only [hAz, ← Finset.sum_mul, hmass]
            · have e1 := hsplit2 (m+1) a Lc Lc (fun x _ => Φ x)
              have e2 := hsplit2 m a Lc Lc (fun x _ => Φ x)

              rw [e1, e2, ih 0 Lc (fun x => Φ (1 + x)) (by omega), ih (a+1) Lc Φ (by omega)]
        have hM : ∀ (φ : ℕ → ℝ), Monotone φ → ∀ m a Lc, Lc ≤ m →
            ∑ β : Fin m → Bool, V a m β * φ (arrivalsIn β 0 Lc) ≤
            L.tail a * ∑ β : Fin m → Bool, V 0 m β * φ (1 + arrivalsIn β 0 Lc) := by
          intro φ hφ m
          induction m with
          | zero =>
            intro a Lc hL
            obtain rfl : Lc = 0 := by omega
            simp only [hAz, ← Finset.sum_mul, hmass, htail0, add_zero, one_mul]
            exact mul_le_mul_of_nonneg_left (hφ (by norm_num)) (htailnn a)
          | succ m ih =>
            intro a Lc hL
            rcases Lc with _ | Lc
            · simp only [hAz, ← Finset.sum_mul, hmass, htail0, add_zero, one_mul]
              exact mul_le_mul_of_nonneg_left (hφ (by norm_num)) (htailnn a)
            · have e1 := hsplit2 m a Lc Lc (fun x _ => φ x)

              rw [e1]
              have i1 := ih (a+1) Lc (by omega)
              have i2 : ∑ β : Fin m → Bool, V 0 m β * φ (1 + arrivalsIn β 0 Lc) ≤
                  ∑ β : Fin (m+1) → Bool, V 0 (m+1) β * φ (1 + arrivalsIn β 0 (Lc+1)) := by
                rw [← hmarg m 0 Lc (fun x => φ (1 + x)) (by omega)]
                apply Finset.sum_le_sum
                intro β _
                apply mul_le_mul_of_nonneg_left _ (hVnn _ _ _)
                apply hφ
                have := hAmono _ β Lc
                omega
              have hp := L.nonneg (a+1)
              have ht := htailnn (a+1)
              have ta := htails a
              have : L.tail a * ∑ β : Fin (m+1) → Bool, V 0 (m+1) β * φ (1 + arrivalsIn β 0 (Lc+1)) ≥
                  L.tail a * ∑ β : Fin m → Bool, V 0 m β * φ (1 + arrivalsIn β 0 Lc) :=
                mul_le_mul_of_nonneg_left i2 (htailnn a)
              calc _ ≤ L.p (a+1) * ∑ β : Fin m → Bool, V 0 m β * φ (1 + arrivalsIn β 0 Lc) +
                    L.tail (a+1) * ∑ β : Fin m → Bool, V 0 m β * φ (1 + arrivalsIn β 0 Lc) := by linarith
                _ = L.tail a * ∑ β : Fin m → Bool, V 0 m β * φ (1 + arrivalsIn β 0 Lc) := by rw [ta]; ring
                _ ≤ _ := this
        have halg : ∀ X s2 F1 F2 G1 G2 H1 H2 : ℝ, 0 ≤ X → 0 ≤ s2 → H1 ≤ F1*G1 → s2*H2 ≤ F2*G2 →
              F2 ≤ s2*F1 → s2*G1 ≤ G2 → (s2 = 0 → F2 = 0 ∧ G2 = 0 ∧ H2 = 0) →
              (X + s2)*(X*H1 + H2) ≤ (X*F1+F2)*(X*G1+G2) := by
          intro X s2 F1 F2 G1 G2 H1 H2 hX hs h1 h2 h3 h4 h0
          rcases hs.lt_or_eq with hs | hs
          · have K : H2 + s2*H1 ≤ F1*G2 + F2*G1 := by
              have : s2*(H2 + s2*H1) ≤ s2*(F1*G2 + F2*G1) := by
                nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4), mul_le_mul_of_nonneg_left h1 (sq_nonneg s2)]
              exact le_of_mul_le_mul_left this hs
            nlinarith [mul_le_mul_of_nonneg_left K hX, mul_le_mul_of_nonneg_left h1 (sq_nonneg X)]
          · obtain ⟨e1, e2, e3⟩ := h0 hs.symm
            subst e1 e2 e3; rw [← hs]
            nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg X)]
        have hH : ∀ m a (φ ψ : ℕ → ℝ), Monotone φ → Antitone ψ → ∀ l r, l ≤ m → r ≤ m →
            L.tail a * ∑ β : Fin m → Bool, V a m β * (φ (arrivalsIn β 0 l) * ψ (arrivalsIn β 0 r)) ≤
            (∑ β : Fin m → Bool, V a m β * φ (arrivalsIn β 0 l)) *
              (∑ β : Fin m → Bool, V a m β * ψ (arrivalsIn β 0 r)) := by
          intro m
          induction m with
          | zero =>
            intro a φ ψ _ _ l r hl hr
            obtain rfl : l = 0 := by omega
            obtain rfl : r = 0 := by omega
            simp only [hAz, ← Finset.sum_mul, hmass]; nlinarith
          | succ m ih =>
            intro a φ ψ hφ hψ l r hl hr
            rcases l with _ | l
            · simp only [hAz, ← Finset.sum_mul, hmass]
              have : ∑ β : Fin (m+1) → Bool, V a (m+1) β * (φ 0 * ψ (arrivalsIn β 0 r)) =
                  φ 0 * ∑ β : Fin (m+1) → Bool, V a (m+1) β * ψ (arrivalsIn β 0 r) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
              rw [this]; nlinarith
            rcases r with _ | r
            · simp only [hAz, ← Finset.sum_mul, hmass]
              have : ∑ β : Fin (m+1) → Bool, V a (m+1) β * (φ (arrivalsIn β 0 (l+1)) * ψ 0) =
                  ψ 0 * ∑ β : Fin (m+1) → Bool, V a (m+1) β * φ (arrivalsIn β 0 (l+1)) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
              rw [this]; nlinarith
            have e1 := hsplit2 m a l r (fun x y => φ x * ψ y)
            have e2 := hsplit2 m a l l (fun x _ => φ x)
            have e3 := hsplit2 m a r r (fun _ y => ψ y)
            rw [e1, e2, e3, htails a]
            have i1 := ih 0 (fun x => φ (1 + x)) (fun x => ψ (1 + x))
              (fun x y h => hφ (by omega)) (fun x y h => hψ (by omega)) l r (by omega) (by omega)
            rw [htail0, one_mul] at i1
            have i2 := ih (a+1) φ ψ hφ hψ l r (by omega) (by omega)
            have i3 := hM φ hφ m (a+1) l (by omega)
            have i4 := hM (fun x => - ψ x) (fun x y h => neg_le_neg (hψ h)) m (a+1) r (by omega)
            simp only [mul_neg, Finset.sum_neg_distrib] at i4
            apply halg _ _ _ _ _ _ _ _ (L.nonneg _) (htailnn _) i1 i2 i3 (by linarith)
            intro h0
            have hz : ∀ β, V (a+1) m β = 0 := by
              intro β
              have := (Finset.sum_eq_zero_iff_of_nonneg (fun β _ => hVnn m (a+1) β)).1
                ((hmass m (a+1)).trans h0) β (Finset.mem_univ _)
              exact this
            simp [hz]
        have hq : ∀ m, l ≤ m → ∑ β : Fin m → Bool, V 0 m β * (if k ≤ arrivalsIn β 0 l then (1:ℝ) else 0)
            = eventProb L k l := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => simp only [hbridge]; rfl
          | succ m hm ih => rw [hmarg m 0 l (fun x => if k ≤ x then (1:ℝ) else 0) hm]; exact ih
        set q := eventProb L k l with hqdef
        obtain ⟨NQ, hNQ⟩ : ∃ NQ : (m : ℕ) → (Fin m → Bool) → ℕ → ℝ, ∀ m β R, NQ m β R =
            ∑ i ∈ Finset.range R, (if GamblersFallacy.arrival β (i+1) = true then
              ((if k ≤ arrivalsIn β (i+1) (i+1+l) then (1:ℝ) else 0) - q) else 0) := ⟨_, fun _ _ _ => rfl⟩
        have hNQ0 : ∀ m β, NQ m β 0 = 0 := by intro m β; rw [hNQ]; simp
        have hNQs : ∀ m b (β : Fin m → Bool) R, NQ (m+1) (Fin.cons b β) (R+1) =
            (if b = true then ((if k ≤ arrivalsIn β 0 l then (1:ℝ) else 0) - q) else 0) + NQ m β R := by
          intro m b β R
          rw [hNQ, hNQ, Finset.sum_range_succ', add_comm]
          congr 1
          · have h1 := hA m b β 0 l
            have h2 := harr m b β 0
            simp only [zero_add] at h1 h2 ⊢
            rw [h1, h2]
            simp
          · apply Finset.sum_congr rfl
            intro i _
            rw [harr, if_neg (show i + 1 ≠ 0 by omega), hA m b β (i+1) l]
        have hT : ∀ m a R (c : ℝ), 1 ≤ c → R + l ≤ m →
            ∑ β : Fin m → Bool, V a m β * (NQ m β R / (c + (arrivalsIn β 0 R : ℝ))) ≤ 0 := by
          intro m
          induction m with
          | zero =>
            intro a R c hc hR
            obtain rfl : R = 0 := by omega
            simp [hNQ0]
          | succ m ih =>
            intro a R c hc hR
            rcases R with _ | R
            · simp [hNQ0]
            have hφ : Monotone (fun x : ℕ => if k ≤ x then (1:ℝ) else 0) := by
              intro x y h; dsimp only; split_ifs <;> first | (exfalso; omega) | norm_num
            have hψ : Antitone (fun x : ℕ => 1 / (c + 1 + (x:ℝ))) := by
              intro x y h
              dsimp only
              apply one_div_le_one_div_of_le (by positivity)
              have : (x:ℝ) ≤ y := by exact_mod_cast h
              linarith
            have hHar := hH m 0 _ _ hφ hψ l R (by omega) (by omega)
            rw [htail0, one_mul, hq m (by omega)] at hHar
            have i1 := ih 0 R (c+1) (by linarith) (by omega)
            have i2 := ih (a+1) R c hc (by omega)
            rw [hsplit]
            have k1 : ∀ β : Fin m → Bool, V a (m+1) (Fin.cons true β) * (NQ (m+1) (Fin.cons true β) (R+1) /
                (c + (arrivalsIn (Fin.cons true β : Fin (m+1) → Bool) 0 (R+1) : ℝ))) =
                L.p (a+1) * (V 0 m β * ((if k ≤ arrivalsIn β 0 l then (1:ℝ) else 0) * (1 / (c + 1 + (arrivalsIn β 0 R : ℝ))))
                  - q * (V 0 m β * (1 / (c + 1 + (arrivalsIn β 0 R : ℝ))))
                  + V 0 m β * (NQ m β R / (c + 1 + (arrivalsIn β 0 R : ℝ)))) := by
              intro β
              rw [hWt, hNQs, hA0]
              simp only [if_true]
              push_cast
              ring
            have k2 : ∀ β : Fin m → Bool, V a (m+1) (Fin.cons false β) * (NQ (m+1) (Fin.cons false β) (R+1) /
                (c + (arrivalsIn (Fin.cons false β : Fin (m+1) → Bool) 0 (R+1) : ℝ))) =
                V (a+1) m β * (NQ m β R / (c + (arrivalsIn β 0 R : ℝ))) := by
              intro β
              rw [hWf, hNQs, hA0]
              simp
            rw [Finset.sum_congr rfl (fun β _ => k1 β), Finset.sum_congr rfl (fun β _ => k2 β),
              ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hp := L.nonneg (a+1)
            have : ∑ β : Fin m → Bool, V 0 m β * ((if k ≤ arrivalsIn β 0 l then (1:ℝ) else 0) * (1 / (c + 1 + (arrivalsIn β 0 R : ℝ))))
                - q * ∑ β : Fin m → Bool, V 0 m β * (1 / (c + 1 + (arrivalsIn β 0 R : ℝ)))
                + ∑ β : Fin m → Bool, V 0 m β * (NQ m β R / (c + 1 + (arrivalsIn β 0 R : ℝ))) ≤ 0 := by
              linarith
            nlinarith [mul_nonneg hp (neg_nonneg.2 this)]
        have hφ : Monotone (fun x : ℕ => if k ≤ x then (1:ℝ) else 0) := by
          intro x y h; dsimp only; split_ifs <;> first | (exfalso; omega) | norm_num
        have hψ1 : Antitone (fun x : ℕ => 1 / (1 + (x:ℝ))) := by
          intro x y h
          dsimp only
          apply one_div_le_one_div_of_le (by positivity)
          have : (x:ℝ) ≤ y := by exact_mod_cast h
          linarith
        have hpt : ∀ n (ω : Fin n → Bool), l ≤ n → eventEstimate k l ω - q =
            (if k ≤ arrivalsIn ω 0 l then (1:ℝ) else 0) * (1 / (1 + (arrivalsIn ω 0 (n-l) : ℝ))) -
            q * (1 / (1 + (arrivalsIn ω 0 (n-l) : ℝ))) +
            NQ n ω (n-l) / (1 + (arrivalsIn ω 0 (n-l) : ℝ)) := by
          intro n ω hn
          unfold eventEstimate
          have hnum : ((((Finset.range (n - l + 1)).filter fun i =>
              GamblersFallacy.arrival ω i = true ∧ k ≤ arrivalsIn ω i (i + l)).card : ℕ) : ℝ) =
              (if k ≤ arrivalsIn ω 0 l then (1:ℝ) else 0) + ∑ i ∈ Finset.range (n-l),
                (if GamblersFallacy.arrival ω (i+1) = true ∧ k ≤ arrivalsIn ω (i+1) (i+1+l) then (1:ℝ) else 0) := by
            rw [Finset.card_filter, Finset.sum_range_succ', add_comm]
            push_cast
            congr 1
            simp [GamblersFallacy.arrival]
          have hden : ((((Finset.range (n - l + 1)).filter fun i =>
              GamblersFallacy.arrival ω i = true).card : ℕ) : ℝ) = 1 + (arrivalsIn ω 0 (n-l) : ℝ) := by
            have e1 : ∑ i ∈ Finset.range (n-l), (if GamblersFallacy.arrival ω (i+1) = true then (1:ℝ) else 0) =
                ∑ i ∈ Finset.range (n-l), (if GamblersFallacy.arrival ω (0+1+i) = true then (1:ℝ) else 0) :=
              Finset.sum_congr rfl (fun i _ => by rw [show 0+1+i = i+1 by omega])
            have h0 : GamblersFallacy.arrival ω 0 = true := by simp [GamblersFallacy.arrival]
            rw [Finset.card_filter, Finset.sum_range_succ', hcnt ω 0 (n-l), Nat.sub_zero]
            push_cast
            rw [e1, if_pos h0]
            ring
          have hNQ' : NQ n ω (n-l) = ∑ i ∈ Finset.range (n-l),
                (if GamblersFallacy.arrival ω (i+1) = true ∧ k ≤ arrivalsIn ω (i+1) (i+1+l) then (1:ℝ) else 0)
                - q * (arrivalsIn ω 0 (n-l) : ℝ) := by
            rw [hNQ, hcnt ω 0 (n-l), Nat.sub_zero]
            push_cast
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [show 0 + 1 + i = i + 1 by omega]
            by_cases h1 : GamblersFallacy.arrival ω (i+1) = true <;>
              by_cases h2 : k ≤ arrivalsIn ω (i+1) (i+1+l) <;> simp [h1, h2]
          rw [hnum, hden, hNQ']
          have : (0:ℝ) < 1 + (arrivalsIn ω 0 (n-l) : ℝ) := by positivity
          field_simp
          ring
        have hdecomp : ∀ n, l ≤ n → expectedEventEstimate L n k l - q =
            (∑ ω : Fin n → Bool, V 0 n ω * ((if k ≤ arrivalsIn ω 0 l then (1:ℝ) else 0) *
              (1 / (1 + (arrivalsIn ω 0 (n-l) : ℝ))))) -
            q * (∑ ω : Fin n → Bool, V 0 n ω * (1 / (1 + (arrivalsIn ω 0 (n-l) : ℝ)))) +
            ∑ ω : Fin n → Bool, V 0 n ω * (NQ n ω (n-l) / (1 + (arrivalsIn ω 0 (n-l) : ℝ))) := by
          intro n hn
          have hm := hmass n 0
          rw [htail0] at hm
          unfold expectedEventEstimate
          simp only [← hbridge]
          have e : ∑ ω : Fin n → Bool, V 0 n ω * eventEstimate k l ω - q =
              ∑ ω : Fin n → Bool, V 0 n ω * (eventEstimate k l ω - q) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, one_mul]
          rw [e, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ω _
          rw [hpt n ω hn]
          ring
        have hpart1 : ∀ n, l ≤ n → expectedEventEstimate L n k l ≤ q := by
          intro n hn
          have hd := hdecomp n hn
          have hHar := hH n 0 _ _ hφ hψ1 l (n-l) hn (by omega)
          rw [htail0, one_mul, hq n hn] at hHar
          have hT1 := hT n 0 (n-l) 1 le_rfl (by omega)
          linarith
        refine ⟨hpart1, ?_⟩
        have halg' : ∀ X s2 F1 F2 G1 G2 H1 H2 : ℝ, 0 < X → 0 < s2 → H1 ≤ F1*G1 → s2*H2 ≤ F2*G2 →
              F2 < s2*F1 → s2*G1 < G2 →
              (X + s2)*(X*H1 + H2) < (X*F1+F2)*(X*G1+G2) := by
          intro X s2 F1 F2 G1 G2 H1 H2 hX hs h1 h2 h3 h4
          have K : H2 + s2*H1 < F1*G2 + F2*G1 := by
            have : s2*(H2 + s2*H1) < s2*(F1*G2 + F2*G1) := by
              nlinarith [mul_pos (sub_pos.2 h3) (sub_pos.2 h4), mul_le_mul_of_nonneg_left h1 (sq_nonneg s2)]
            exact lt_of_mul_lt_mul_left this hs.le
          nlinarith [mul_lt_mul_of_pos_left K hX, mul_le_mul_of_nonneg_left h1 (sq_nonneg X)]
        have hJ : 1 ≤ L.J := by
          by_contra h
          have := L.sum_eq_one
          rw [Finset.Icc_eq_empty (by omega)] at this
          simp at this
        have hp1 : 0 < L.p 1 := hpos 1 (by simp; omega)
        have hpJ : ∀ a, 0 < L.tail (a+1) → 0 < L.p (a+1) := by
          intro a ht
          apply hpos
          simp only [Finset.mem_Icc]
          by_contra h
          have : L.tail (a+1) = 0 := by
            unfold InterArrivalLaw.tail
            rw [Finset.Ioc_eq_empty (by omega)]; simp
          linarith
        have hAle : ∀ m (β : Fin m → Bool) L', arrivalsIn β 0 (L'+1) ≤ arrivalsIn β 0 L' + 1 := by
          intro m β L'
          rw [hcnt, hcnt, Nat.sub_zero, Nat.sub_zero, Finset.sum_range_succ]
          split_ifs <;> omega
        have hAleL : ∀ m (β : Fin m → Bool) L', arrivalsIn β 0 L' ≤ L' := by
          intro m β L'
          unfold arrivalsIn
          calc _ ≤ (Finset.Ioc 0 L').card := Finset.card_filter_le _ _
            _ = L' := by simp
        have hbase : ∀ m a, ∑ β : Fin (m+1) → Bool, V a (m+1) β *
            (if arrivalsIn β 0 0 = 0 ∧ arrivalsIn β 0 (0+1) = 0 then (1:ℝ) else 0) = L.tail (a+1) := by
          intro m a
          rw [hsplit]
          simp only [hA0, hAz, hWt, hWf]
          simp [hmass]
        have hFull : ∀ Lc m, Lc + 1 ≤ m → 0 < L.tail 1 → 0 < ∑ β : Fin m → Bool, V 0 m β *
            (if arrivalsIn β 0 Lc = Lc ∧ arrivalsIn β 0 (Lc+1) = Lc then (1:ℝ) else 0) := by
          intro Lc
          induction Lc with
          | zero =>
            intro m hm ht
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [hbase]; simpa using ht
          | succ Lc ih =>
            intro m hm ht
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have e := hsplit2 m' 0 Lc (Lc+1) (fun x y => if x = Lc + 1 ∧ y = Lc + 1 then (1:ℝ) else 0)
            rw [e]
            have i1 := ih m' (by omega) ht
            have e2 : ∑ β : Fin m' → Bool, V 0 m' β * (if 1 + arrivalsIn β 0 Lc = Lc + 1 ∧
                1 + arrivalsIn β 0 (Lc+1) = Lc + 1 then (1:ℝ) else 0) =
                ∑ β : Fin m' → Bool, V 0 m' β *
                  (if arrivalsIn β 0 Lc = Lc ∧ arrivalsIn β 0 (Lc+1) = Lc then (1:ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro β _
              congr 1
              apply if_congr _ rfl rfl
              omega
            rw [e2]
            have : 0 ≤ ∑ β : Fin m' → Bool, V (0+1) m' β * (if arrivalsIn β 0 Lc = Lc + 1 ∧
                arrivalsIn β 0 (Lc+1) = Lc + 1 then (1:ℝ) else 0) :=
              Finset.sum_nonneg (fun β _ => mul_nonneg (hVnn _ _ _) (by split_ifs <;> norm_num))
            have := mul_pos hp1 i1
            simp only [zero_add] at *
            linarith
        have htailmono : ∀ a, L.tail (a+1) ≤ L.tail 1 := by
          intro a
          unfold InterArrivalLaw.tail
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x; simp only [Finset.mem_Ioc]; omega
          · intro j _ _; exact L.nonneg j
        have hind : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P] m a l' r',
            0 ≤ ∑ β : Fin m → Bool, V a m β * (if P (arrivalsIn β 0 l') (arrivalsIn β 0 r') then (1:ℝ) else 0) :=
          fun P _ m a l' r' => Finset.sum_nonneg (fun β _ => mul_nonneg (hVnn _ _ _) (by split_ifs <;> norm_num))
        have hClaim : ∀ Lc m a k', Lc + 1 ≤ m → k' ≤ Lc →
            0 < ∑ β : Fin m → Bool, V a m β * (if arrivalsIn β 0 (Lc+1) < k'+1 then (1:ℝ) else 0) →
            0 < ∑ β : Fin m → Bool, V a m β *
              (if arrivalsIn β 0 Lc = k' ∧ arrivalsIn β 0 (Lc+1) = k' then (1:ℝ) else 0) := by
          intro Lc
          induction Lc with
          | zero =>
            intro m a k' hm hk hN
            obtain rfl : k' = 0 := by omega
            have : ∑ β : Fin m → Bool, V a m β * (if arrivalsIn β 0 0 = 0 ∧ arrivalsIn β 0 (0+1) = 0 then (1:ℝ) else 0)
                = ∑ β : Fin m → Bool, V a m β * (if arrivalsIn β 0 (0+1) < 0+1 then (1:ℝ) else 0) := by
              apply Finset.sum_congr rfl; intro β _
              congr 1
              apply if_congr _ rfl rfl
              rw [hAz]; omega
            rw [this]; exact hN
          | succ Lc ih =>
            intro m a k' hm hk hN
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have e1 := hsplit2 m' a (Lc+1) (Lc+1) (fun x _ => if x < k'+1 then (1:ℝ) else 0)
            have e2 := hsplit2 m' a Lc (Lc+1) (fun x y => if x = k' ∧ y = k' then (1:ℝ) else 0)
            rw [e1] at hN
            rw [e2]
            have hpa := L.nonneg (a+1)
            have n1 := hind (fun x y => 1 + x = k' ∧ 1 + y = k') m' 0 Lc (Lc+1)
            have n2 := hind (fun x y => x = k' ∧ y = k') m' (a+1) Lc (Lc+1)
            by_cases hc : 0 < L.p (a+1) * ∑ β : Fin m' → Bool, V 0 m' β *
                (if 1 + arrivalsIn β 0 (Lc+1) < k'+1 then (1:ℝ) else 0)
            · have hpa' : 0 < L.p (a+1) := by
                rcases hpa.lt_or_eq with h | h
                · exact h
                · rw [← h, zero_mul] at hc; exact absurd hc (lt_irrefl _)
              have hS : 0 < ∑ β : Fin m' → Bool, V 0 m' β *
                  (if 1 + arrivalsIn β 0 (Lc+1) < k'+1 then (1:ℝ) else 0) := by
                by_contra h; push Not at h; nlinarith
              obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := by
                rcases k' with _ | k''
                · exfalso
                  have : ∑ β : Fin m' → Bool, V 0 m' β *
                      (if 1 + arrivalsIn β 0 (Lc+1) < 0+1 then (1:ℝ) else 0) = 0 := by
                    apply Finset.sum_eq_zero; intro β _; rw [if_neg (by omega), mul_zero]
                  linarith
                · exact ⟨k'', rfl⟩
              have hS' : 0 < ∑ β : Fin m' → Bool, V 0 m' β *
                  (if arrivalsIn β 0 (Lc+1) < k''+1 then (1:ℝ) else 0) := by
                convert hS using 2 with β
                congr 1; apply if_congr _ rfl rfl; omega
              have i1 := ih m' 0 k'' (by omega) (by omega) hS'
              have i1' : 0 < ∑ β : Fin m' → Bool, V 0 m' β *
                  (if 1 + arrivalsIn β 0 Lc = k''+1 ∧ 1 + arrivalsIn β 0 (Lc+1) = k''+1 then (1:ℝ) else 0) := by
                convert i1 using 2 with β
                congr 1; apply if_congr _ rfl rfl; omega
              have := mul_pos hpa' i1'
              linarith
            · push Not at hc
              have hS2 : 0 < ∑ β : Fin m' → Bool, V (a+1) m' β *
                  (if arrivalsIn β 0 (Lc+1) < k'+1 then (1:ℝ) else 0) := by linarith
              by_cases hk' : k' ≤ Lc
              · have := ih m' (a+1) k' (by omega) hk' hS2
                nlinarith [mul_nonneg hpa n1]
              · obtain rfl : k' = Lc + 1 := by omega
                have ht : 0 < L.tail (a+1) := by
                  have : ∑ β : Fin m' → Bool, V (a+1) m' β *
                      (if arrivalsIn β 0 (Lc+1) < Lc+1+1 then (1:ℝ) else 0) ≤ L.tail (a+1) := by
                    rw [← hmass m' (a+1)]
                    apply Finset.sum_le_sum; intro β _
                    have := hVnn m' (a+1) β
                    split_ifs <;> nlinarith
                  linarith
                have hpa' := hpJ a ht
                have ht1 : 0 < L.tail 1 := lt_of_lt_of_le ht (htailmono a)
                have i1 := hFull Lc m' (by omega) ht1
                have i1' : 0 < ∑ β : Fin m' → Bool, V 0 m' β *
                    (if 1 + arrivalsIn β 0 Lc = Lc+1 ∧ 1 + arrivalsIn β 0 (Lc+1) = Lc+1 then (1:ℝ) else 0) := by
                  convert i1 using 2 with β
                  congr 1; apply if_congr _ rfl rfl; omega
                have := mul_pos hpa' i1'
                linarith
        have hVT : ∀ m, 0 < V 0 m (fun _ => true) := by
          intro m
          induction m with
          | zero => rw [hW0, htail0]; norm_num
          | succ m ih =>
            have : (fun _ : Fin (m+1) => true) = Fin.cons true (fun _ : Fin m => true) := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            rw [this, hWt]; exact mul_pos hp1 ih
        have hAT : ∀ m r, r + 1 ≤ m → arrivalsIn (fun _ : Fin m => true) 0 (r+1) =
            arrivalsIn (fun _ : Fin m => true) 0 r + 1 := by
          intro m r hr
          have : GamblersFallacy.arrival (fun _ : Fin m => true) (0+1+r) = true := by
            unfold GamblersFallacy.arrival; split_ifs <;> first | rfl | omega
          rw [hcnt, hcnt, Nat.sub_zero, Nat.sub_zero, Finset.sum_range_succ, if_pos this]
        intro n hn hq1
        have hk1 : 1 ≤ k := by
          by_contra h
          have hk0 : k = 0 := by omega
          have := hq l le_rfl
          simp only [hk0, zero_le, if_true, mul_one, hmass, htail0] at this
          linarith
        obtain ⟨l', hl'⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨R', hR'⟩ : ∃ R', m + 1 - l = R' + 1 := ⟨m - l, by omega⟩
        have hd := hdecomp (m+1) (by omega)
        have hT1 := hT (m+1) 0 (m+1-l) 1 le_rfl (by omega)
        rw [hR'] at hd hT1
        rw [hl'] at hd
        have hRm : R' ≤ m := by omega
        have hlm : l' ≤ m := by omega
        have hψ' : Antitone (fun x : ℕ => 1 / (1 + (1 + (x:ℝ)))) := by
          intro x y h
          dsimp only
          apply one_div_le_one_div_of_le (by positivity)
          have : (x:ℝ) ≤ y := by exact_mod_cast h
          linarith
        have hφ' : Monotone (fun x : ℕ => if k ≤ 1 + x then (1:ℝ) else 0) := by
          intro x y h; dsimp only; split_ifs <;> first | (exfalso; omega) | norm_num
        have hXs : L.p (0+1) + L.tail (0+1) = 1 := by rw [← htails 0, htail0]
        -- F part
        have hqn := hq (m+1) (by omega)
        rw [hl'] at hqn
        have hFq : q < ∑ β : Fin m → Bool, V 0 m β * (if k ≤ 1 + arrivalsIn β 0 l' then (1:ℝ) else 0) := by
          rw [← hmarg m 0 l' (fun x => if k ≤ 1 + x then (1:ℝ) else 0) hlm]
          have hN : 0 < ∑ β : Fin (m+1) → Bool, V 0 (m+1) β *
              (if arrivalsIn β 0 (l'+1) < (k-1)+1 then (1:ℝ) else 0) := by
            have : ∀ β : Fin (m+1) → Bool, V 0 (m+1) β * (if arrivalsIn β 0 (l'+1) < (k-1)+1 then (1:ℝ) else 0)
                = V 0 (m+1) β - V 0 (m+1) β * (if k ≤ arrivalsIn β 0 (l'+1) then (1:ℝ) else 0) := by
              intro β; split_ifs <;> first | (exfalso; omega) | ring
            rw [Finset.sum_congr rfl (fun β _ => this β), Finset.sum_sub_distrib, hmass, htail0, hqn]
            linarith
          have hC := hClaim l' (m+1) 0 (k-1) (by omega) (by omega) hN
          rw [← hqn, ← sub_pos, ← Finset.sum_sub_distrib]
          refine lt_of_lt_of_le hC (Finset.sum_le_sum ?_)
          intro β _
          rw [← mul_sub]
          apply mul_le_mul_of_nonneg_left _ (hVnn _ _ _)
          have hx := hAle _ β l'
          have hy := hAmono _ β l'
          split_ifs <;> first | (exfalso; omega) | norm_num
        -- G part
        have hGs : ∀ s2 : ℝ, 0 < s2 → s2 = L.tail (0+1) →
            s2 * ∑ β : Fin m → Bool, V 0 m β * (1 / (1 + ((1 + arrivalsIn β 0 R' : ℕ) : ℝ))) <
            ∑ β : Fin m → Bool, V (0+1) m β * (1 / (1 + (arrivalsIn β 0 R' : ℝ))) := by
          intro s2 hs2 hs2e
          rcases R' with _ | r
          · simp only [hAz, ← Finset.sum_mul, hmass, htail0, ← hs2e]
            norm_num; linarith
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have e := hsplit2 m' (0+1) r r (fun _ y => 1 / (1 + (y:ℝ)))
            rw [e]
            have i4 := hM (fun x => - (1 / (1 + (x:ℝ)))) (fun x y h => neg_le_neg (hψ1 h)) m' (0+1+1) r (by omega)
            simp only [mul_neg, Finset.sum_neg_distrib] at i4
            have hY := hmarg m' 0 r (fun x => 1 / (1 + ((1 + x : ℕ) : ℝ))) (by omega)
            have hlt : ∑ β : Fin (m'+1) → Bool, V 0 (m'+1) β * (1 / (1 + ((1 + arrivalsIn β 0 (r+1) : ℕ) : ℝ))) <
                ∑ β : Fin (m'+1) → Bool, V 0 (m'+1) β * (1 / (1 + ((1 + arrivalsIn β 0 r : ℕ) : ℝ))) := by
              apply Finset.sum_lt_sum
              · intro β _
                apply mul_le_mul_of_nonneg_left _ (hVnn _ _ _)
                apply one_div_le_one_div_of_le (by positivity)
                have := hAmono _ β r
                have : ((1 + arrivalsIn β 0 r : ℕ) : ℝ) ≤ ((1 + arrivalsIn β 0 (r+1) : ℕ) : ℝ) := by
                  exact_mod_cast (by omega)
                linarith
              · refine ⟨fun _ => true, Finset.mem_univ _, ?_⟩
                apply mul_lt_mul_of_pos_left _ (hVT _)
                apply one_div_lt_one_div_of_lt (by positivity)
                rw [hAT (m'+1) r (by omega)]
                push_cast; linarith
            have ht2 := htails (0+1)
            have hp2 := L.nonneg (0+1+1)
            simp only [Nat.cast_add, Nat.cast_one] at hY hlt i4 ⊢
            rw [hY] at hlt
            have hYnn : 0 ≤ ∑ β : Fin m' → Bool, V 0 m' β * (1 / (1 + (1 + (arrivalsIn β 0 r : ℝ)))) :=
              Finset.sum_nonneg (fun β _ => mul_nonneg (hVnn _ _ _) (by positivity))
            have key : L.tail (0+1) * ∑ β : Fin m' → Bool, V 0 m' β * (1 / (1 + (1 + (arrivalsIn β 0 r : ℝ)))) ≤
                L.p (0+1+1) * ∑ β : Fin m' → Bool, V 0 m' β * (1 / (1 + (1 + (arrivalsIn β 0 r : ℝ)))) +
                ∑ β : Fin m' → Bool, V (0+1+1) m' β * (1 / (1 + (arrivalsIn β 0 r : ℝ))) := by
              rw [ht2]; linarith
            rw [← hs2e] at key
            nlinarith [mul_lt_mul_of_pos_left hlt hs2]
        have e1 := hsplit2 m 0 l' R' (fun x y => (if k ≤ x then (1:ℝ) else 0) * (1 / (1 + (y:ℝ))))
        have e3 := hsplit2 m 0 R' R' (fun _ y => 1 / (1 + (y:ℝ)))
        have e2 := hsplit2 m 0 l' l' (fun x _ => if k ≤ x then (1:ℝ) else 0)
        simp only [Nat.cast_add, Nat.cast_one] at e1 e3 hGs
        rw [e2] at hqn
        have h1 := hH m 0 _ _ hφ' hψ' l' R' hlm hRm
        rw [htail0, one_mul] at h1
        have h2 := hH m (0+1) _ _ hφ hψ1 l' R' hlm hRm
        have hF2 : 0 ≤ ∑ β : Fin m → Bool, V (0+1) m β * (if k ≤ arrivalsIn β 0 l' then (1:ℝ) else 0) :=
          Finset.sum_nonneg (fun β _ => mul_nonneg (hVnn _ _ _) (by split_ifs <;> norm_num))
        have hs2F1 : L.tail (0+1) * ∑ β : Fin m → Bool, V 0 m β * (if k ≤ 1 + arrivalsIn β 0 l' then (1:ℝ) else 0)
            = ∑ β : Fin m → Bool, V 0 m β * (if k ≤ 1 + arrivalsIn β 0 l' then (1:ℝ) else 0) -
              L.p (0+1) * ∑ β : Fin m → Bool, V 0 m β * (if k ≤ 1 + arrivalsIn β 0 l' then (1:ℝ) else 0) := by
          linear_combination (∑ β : Fin m → Bool, V 0 m β * (if k ≤ 1 + arrivalsIn β 0 l' then (1:ℝ) else 0)) * hXs
        have h3 : ∑ β : Fin m → Bool, V (0+1) m β * (if k ≤ arrivalsIn β 0 l' then (1:ℝ) else 0) <
            L.tail (0+1) * ∑ β : Fin m → Bool, V 0 m β * (if k ≤ 1 + arrivalsIn β 0 l' then (1:ℝ) else 0) := by
          rw [hs2F1]; linarith
        have hs2pos : 0 < L.tail (0+1) := by
          rcases (htailnn (0+1)).lt_or_eq with h | h
          · exact h
          · rw [← h, zero_mul] at h3; linarith
        have h4 := hGs _ hs2pos rfl
        have hmain := halg' (L.p (0+1)) (L.tail (0+1)) _ _ _ _ _ _ (show 0 < L.p (0+1) from hp1) hs2pos h1 h2 h3 h4
        rw [hXs, one_mul, hqn] at hmain
        rw [e1, e3] at hd
        rw [hl']
        linarith
