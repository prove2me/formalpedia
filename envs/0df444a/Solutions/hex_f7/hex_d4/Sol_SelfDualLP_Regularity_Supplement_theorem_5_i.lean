-- Prove2me | solution 1 for SelfDualLP.Regularity.Supplement.theorem_5_i
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:40:58.498091+00:00
-- url     : https://prove2.me/submissions/ffab5ea3-9aa1-4493-b767-e22f4e8997e7

import Definitions.hex_77.hex_36.Def_SelfDualLP_Regularity_HLP

open Matrix

open SelfDualLP
open SelfDualLP.Regularity

open SelfDualLP.Regularity

/-- **Theorem 5 (i), corrected** (Ye–Todd–Mizuno 1994, p. 59), under the choice (7)
`y⁰ = 0`, `x⁰ = s⁰ = e`. For arbitrary data `A, b, c` and every `μ > 0` there is a point
`w = (y, x, τ, θ, s, κ)` of `Fₕ°` with `Xs = μe` and `τκ = μ` (equation (10)), and the set of
all such points is exactly `w` with `y` shifted by the vectors `d` with `Aᵀd = 0`, `bᵀd = 0`:
`x, τ, θ, s, κ` are unique, and the whole tuple is unique **if and only if** the only such
`d` is `d = 0`.

The paper states uniqueness of the whole tuple with no condition. Because `y` is free, it
fails when some `d ≠ 0` has `Aᵀd = 0` and `bᵀd = 0` (e.g. `m = n = 1`, `A = 0`, `b = 0`,
`c = 0`, `μ = 1`: every `(t, 1, 1, 1, 1, 1)` is in `Fₕ°` and satisfies (10)). -/
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (μ : ℝ) (hμ : 0 < μ) :
    (∃ w : HLPPoint m n,
      HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) w ∧
      (∀ j, w.x j * w.s j = μ) ∧ w.τ * w.κ = μ ∧
      ∀ v : HLPPoint m n,
        (HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) v ∧
          (∀ j, v.x j * v.s j = μ) ∧ v.τ * v.κ = μ) ↔
        (v.x = w.x ∧ v.τ = w.τ ∧ v.θ = w.θ ∧ v.s = w.s ∧ v.κ = w.κ ∧
          Aᵀ *ᵥ (v.y - w.y) = 0 ∧ b ⬝ᵥ (v.y - w.y) = 0)) ∧
    ((∃! w : HLPPoint m n,
      HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) w ∧
      (∀ j, w.x j * w.s j = μ) ∧ w.τ * w.κ = μ) ↔
      ∀ d : Fin m → ℝ, Aᵀ *ᵥ d = 0 → b ⬝ᵥ d = 0 → d = 0) := by
          have fred : ∀ (κ J : Type) [Fintype κ] [DecidableEq J] (b : J → κ → ℝ) (T : Finset J) (z : κ → ℝ),
              (∀ d : κ → ℝ, (∀ j ∈ T, b j ⬝ᵥ d = 0) → z ⬝ᵥ d = 0) →
              ∃ y : J → ℝ, ∀ k, z k = ∑ j ∈ T, y j * b j k := by
            intro κ J _ _ b T
            induction T using Finset.induction_on with
            | empty =>
              intro z h
              refine ⟨0, fun k => ?_⟩
              have h1 := h z (by simp)
              simp only [dotProduct] at h1
              rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (z i))] at h1
              have := h1 k (Finset.mem_univ k)
              simpa using this
            | insert a T haT ih =>
              intro z h
              by_cases hall : ∀ d : κ → ℝ, (∀ j ∈ T, b j ⬝ᵥ d = 0) → b a ⬝ᵥ d = 0
              · obtain ⟨y, hy⟩ := ih z (fun d hd => h d (by
                  intro j hj
                  rcases Finset.mem_insert.1 hj with rfl | hj
                  · exact hall d hd
                  · exact hd j hj))
                refine ⟨Function.update y a 0, fun k => ?_⟩
                rw [Finset.sum_insert haT, Function.update_self, zero_mul, zero_add, hy k]
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Function.update_of_ne (by rintro rfl; exact haT hj)]
              · push Not at hall
                obtain ⟨d0, hd0, hne⟩ := hall
                let q : ℝ := z ⬝ᵥ d0 / (b a ⬝ᵥ d0)
                have hq : q * (b a ⬝ᵥ d0) = z ⬝ᵥ d0 := div_mul_cancel₀ _ hne
                obtain ⟨y, hy⟩ := ih (z - q • b a) (by
                  intro d hd
                  let p : ℝ := b a ⬝ᵥ d / (b a ⬝ᵥ d0)
                  have hp : p * (b a ⬝ᵥ d0) = b a ⬝ᵥ d := div_mul_cancel₀ _ hne
                  have h1 := h (d - p • d0) (by
                    intro j hj
                    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
                    rcases Finset.mem_insert.1 hj with rfl | hj
                    · rw [hp, sub_self]
                    · rw [hd j hj, hd0 j hj]; simp)
                  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
                  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ← hp]
                  have e : z ⬝ᵥ d - q * (p * b a ⬝ᵥ d0) = z ⬝ᵥ d - p * (q * b a ⬝ᵥ d0) := by ring
                  rw [e, hq]; exact h1)
                refine ⟨Function.update y a q, fun k => ?_⟩
                rw [Finset.sum_insert haT, Function.update_self]
                have h2 := hy k
                simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2
                have h3 : ∑ j ∈ T, Function.update y a q j * b j k = ∑ j ∈ T, y j * b j k := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [Function.update_of_ne (by rintro rfl; exact haT hj)]
                rw [h3, ← h2]; ring
          have newton : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : Matrix (Fin m) ι ℝ) (K : Matrix ι ι ℝ),
              (∀ v, v ⬝ᵥ K *ᵥ v = 0) → ∀ u s r : ι → ℝ, (∀ i, 0 < u i) → (∀ i, 0 < s i) →
              ∃ (du ds : ι → ℝ) (y : Fin m → ℝ), B *ᵥ du = 0 ∧ ds = K *ᵥ du - Bᵀ *ᵥ y ∧
                ∀ i, u i * ds i + s i * du i = r i := by
            intro ι _ _ B K hK u s r hu hs
            let g : Fin m ⊕ ι → Fin m ⊕ ι → ℝ := Sum.elim
              (fun j => Sum.elim (fun _ => 0) (fun i => - B j i))
              (fun k => Sum.elim (fun j => B j k) (fun i => K i k + if i = k then s k / u k else 0))
            obtain ⟨y, hy⟩ := fred (Fin m ⊕ ι) (Fin m ⊕ ι) g Finset.univ
              (Sum.elim (fun _ => 0) (fun i => r i / u i)) (by
                intro d hd
                let z : Fin m → ℝ := fun j => d (Sum.inl j)
                let v : ι → ℝ := fun i => d (Sum.inr i)
                have hBv : B *ᵥ v = 0 := by
                  funext j
                  have h := hd (Sum.inl j) (Finset.mem_univ _)
                  simp only [dotProduct, Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, zero_mul,
                    Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, neg_eq_zero] at h
                  exact h
                have h2 : ∀ k, (z ᵥ* B) k + (v ᵥ* K) k + s k / u k * v k = 0 := by
                  intro k
                  have h := hd (Sum.inr k) (Finset.mem_univ _)
                  simp only [dotProduct, Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, add_mul,
                    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
                  rw [← h, ← add_assoc]
                  congr 1
                  simp only [vecMul, dotProduct, z, v]
                  congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _
                have h3 : ∑ k, s k / u k * v k * v k = 0 := by
                  have e : ((z ᵥ* B) ⬝ᵥ v + (v ᵥ* K) ⬝ᵥ v) + ∑ k, s k / u k * v k * v k = 0 := by
                    simp only [dotProduct]
                    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                    refine Finset.sum_eq_zero fun k _ => ?_
                    rw [← add_mul, ← add_mul, h2 k, zero_mul]
                  rw [← dotProduct_mulVec, ← dotProduct_mulVec, hBv, hK, dotProduct_zero] at e
                  linarith
                have hv0 : ∀ k, v k = 0 := by
                  have hnn : ∀ k ∈ Finset.univ, 0 ≤ s k / u k * v k * v k := by
                    intro k _
                    have := div_pos (hs k) (hu k)
                    nlinarith [mul_nonneg this.le (mul_self_nonneg (v k))]
                  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at h3
                  intro k
                  have h1 := h3 k (Finset.mem_univ k)
                  rw [mul_assoc] at h1
                  rcases mul_eq_zero.1 h1 with h | h
                  · exact absurd h (div_pos (hs k) (hu k)).ne'
                  · exact mul_self_eq_zero.1 h
                simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul,
                  Finset.sum_const_zero, zero_add]
                exact Finset.sum_eq_zero fun k _ => by rw [show d (Sum.inr k) = 0 from hv0 k, mul_zero])
            refine ⟨fun k => y (Sum.inr k), _, fun j => y (Sum.inl j), ?_, rfl, ?_⟩
            · funext j
              have h := hy (Sum.inl j)
              simp only [Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, mul_zero,
                    Finset.sum_const_zero, zero_add] at h
              simp only [mulVec, dotProduct, Pi.zero_apply]
              rw [h]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            · intro i
              have h := hy (Sum.inr i)
              simp only [Fintype.sum_sum_type, g, Sum.elim_inl, Sum.elim_inr, mul_add, mul_neg,
                Finset.sum_neg_distrib, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
                Finset.mem_univ, if_true] at h
              have e1 : (K *ᵥ fun k => y (Sum.inr k)) i = ∑ k, y (Sum.inr k) * K i k :=
                Finset.sum_congr rfl fun i _ => mul_comm _ _
              have e2 : (Bᵀ *ᵥ fun j => y (Sum.inl j)) i = ∑ j, y (Sum.inl j) * B j i :=
        by
                simp only [mulVec, dotProduct, transpose_apply]
                exact Finset.sum_congr rfl fun i _ => mul_comm _ _
              rw [Pi.sub_apply, e1, e2]
              have hu' := (hu i).ne'
              have e3 : u i * (r i / u i) = r i := by field_simp
              have e4 : u i * (s i / u i) = s i := by field_simp
              rw [← e3, h]
              have e5 : y (Sum.inr i) * (u i * (s i / u i)) = y (Sum.inr i) * s i := by rw [e4]
              generalize s i / u i = w at *
              nlinarith
          have core : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B : Matrix (Fin m) ι ℝ) (K : Matrix ι ι ℝ),
              (∀ v, v ⬝ᵥ K *ᵥ v = 0) →
              ∃ (u s : ι → ℝ) (y : Fin m → ℝ), B *ᵥ (u - fun _ => μ) = 0 ∧
                s - (fun _ => μ) = K *ᵥ (u - fun _ => μ) - Bᵀ *ᵥ y ∧
                (∀ i, 0 < u i) ∧ (∀ i, 0 < s i) ∧ ∀ i, u i * s i = μ := by
            intro ι _ _ B K hK
            obtain ⟨a, ha, haμ, haμ2⟩ : ∃ a : ℝ, 0 < a ∧ a < μ ∧ a < μ * μ := by
              have hμμ : 0 < μ * μ := mul_pos hμ hμ
              refine ⟨min μ (μ * μ) / 2, half_pos (lt_min hμ hμμ), ?_, ?_⟩
              · have h1 := min_le_left μ (μ * μ)
                linarith
              · have h1 := min_le_right μ (μ * μ)
                linarith
            let S : (ι → ℝ) → (ι → ℝ) → Prop := fun u s => B *ᵥ (u - fun _ => μ) = 0 ∧
              ∃ y : Fin m → ℝ, s - (fun _ => μ) = K *ᵥ (u - fun _ => μ) - Bᵀ *ᵥ y
            have skewd : ∀ (du ds : ι → ℝ) (y : Fin m → ℝ), B *ᵥ du = 0 → ds = K *ᵥ du - Bᵀ *ᵥ y →
                ∑ i, du i * ds i = 0 := by
              intro du ds y h1 h2
              have : du ⬝ᵥ ds = 0 := by
                rw [h2, dotProduct_sub, hK, dotProduct_mulVec, vecMul_transpose, h1, zero_dotProduct, sub_zero]
              exact this
            have Sdiff : ∀ u s u' s', S u s → S u' s' → ∑ i, (u' i - u i) * (s' i - s i) = 0 := by
              rintro u s u' s' ⟨h1, y, h2⟩ ⟨h1', y', h2'⟩
              refine skewd (u' - u) (s' - s) (y' - y) ?_ ?_
              · rw [show u' - u = (u' - fun _ => μ) - (u - fun _ => μ) by abel, mulVec_sub, h1, h1', sub_zero]
              · have e1 : K *ᵥ (u' - u) = K *ᵥ (u' - fun _ => μ) - K *ᵥ (u - fun _ => μ) := by
                  rw [← mulVec_sub]; congr 1; abel
                rw [show s' - s = (s' - fun _ => μ) - (s - fun _ => μ) by abel, h2, h2', mulVec_sub Bᵀ, e1]
                abel
            have S0 : S (fun _ => μ) (fun _ => μ) := by
              refine ⟨?_, 0, ?_⟩
              · rw [sub_self, mulVec_zero]
              · rw [sub_self, mulVec_zero, mulVec_zero, sub_zero]
            let E : (ι → ℝ) → (ι → ℝ) → ℝ := fun u s => ∑ i, (u i * s i - μ) ^ 2
            have hEnn : ∀ u s, 0 ≤ E u s := fun u s => Finset.sum_nonneg fun i _ => sq_nonneg _
            have hEi : ∀ u s i, (u i * s i - μ) ^ 2 ≤ E u s := fun u s i =>
              Finset.single_le_sum (f := fun i => (u i * s i - μ) ^ 2)
                    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
            obtain ⟨E0, hE0⟩ : ∃ E0, E0 = E (fun _ => μ) (fun _ => μ) := ⟨_, rfl⟩
            have hE0nn : 0 ≤ E0 := by rw [hE0]; exact hEnn _ _
            obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * E0 ≤ 2 * a * (μ - a) ∧
                t * (2 + E0 / (2 * a ^ 2)) ≤ 1 := by
              have hd : 0 < μ - a := sub_pos.2 haμ
              have ht : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * y ≤ 1 ∧ t * (2 + x) ≤ 1 := by
                intro x y hx hy
                have p3 : 0 < 2 + x + y := by linarith only [hx, hy]
                have p4 := one_div_pos.2 p3
                have p5 : 1 / (2 + x + y) * (2 + x + y) = 1 := div_mul_cancel₀ _ p3.ne'
                refine ⟨_, p4, ?_⟩
                generalize 1 / (2 + x + y) = t at *
                have p6 := mul_nonneg p4.le hx
                have p7 := mul_nonneg p4.le hy
                refine ⟨?_, ?_, ?_⟩
                · linarith only [p5, p6, p7]
                · linarith only [p5, p6, p7, p4]
                · linarith only [p5, p6, p7]
              have hk : 0 < 2 * a * (μ - a) := mul_pos (mul_pos two_pos ha) hd
              obtain ⟨t, h1, h2, h3, h4⟩ := ht (E0 / (2 * a ^ 2)) (E0 / (2 * a * (μ - a)))
                (div_nonneg hE0nn (mul_pos two_pos (pow_pos ha 2)).le) (div_nonneg hE0nn hk.le)
              refine ⟨t, h1, h2, ?_, h4⟩
              calc t * E0 = t * (E0 / (2 * a * (μ - a))) * (2 * a * (μ - a)) := by
                    rw [mul_assoc, div_mul_cancel₀ _ hk.ne']
                _ ≤ 1 * (2 * a * (μ - a)) := mul_le_mul_of_nonneg_right h3 hk.le
                _ = _ := one_mul _
            have gbound : ∀ x s dx ds : ℝ, 0 < x → 0 < s → a ≤ x * s →
                2 * a * (|dx * ds| + dx * ds) ≤ (x * ds + s * dx) ^ 2 := by
              intro x s dx ds hx hs hxs
              rcases le_total 0 (dx * ds) with h | h
              · rw [abs_of_nonneg h]
                linarith only [sq_nonneg (x * ds - s * dx), mul_le_mul_of_nonneg_right hxs h]
              · rw [abs_of_nonpos h]
                linarith only [sq_nonneg (x * ds + s * dx)]
            have posstep : ∀ x s dx ds t : ℝ, 0 < x → 0 < t →
                (∀ t', 0 < t' → t' ≤ t → 0 < (x + t' * dx) * (s + t' * ds)) → 0 < x + t * dx := by
              intro x s dx ds t hx ht h
              by_contra hc
              have hc := not_lt.1 hc
              have hdx : dx < 0 := by
                by_contra hd
                have hd := not_lt.1 hd
                linarith only [hc, hx, mul_nonneg ht.le hd]
              have hdx2 : 0 < -dx := neg_pos.2 hdx
              have e0 : x / (-dx) * (-dx) = x := div_mul_cancel₀ _ hdx2.ne'
              have e : x + x / (-dx) * dx = 0 := by linarith only [e0]
              have h1 := h (x / (-dx)) (div_pos hx hdx2) (by
                rw [div_le_iff₀ hdx2]; linarith only [hc])
              rw [e, zero_mul] at h1
              exact lt_irrefl _ h1
            have step : ∀ u s, S u s → (∀ i, 0 < u i) → (∀ i, 0 < s i) → (∀ i, a ≤ u i * s i) → E u s ≤ E0 →
                ∃ u' s', S u' s' ∧ (∀ i, 0 < u' i) ∧ (∀ i, 0 < s' i) ∧ (∀ i, a ≤ u' i * s' i) ∧
                  E u' s' ≤ (1 - t) * E u s := by
              rintro u s ⟨hS1, y0, hS2⟩ hu hs hus hEE
              obtain ⟨du, ds, y, hd1, hd2, hd3⟩ := newton ι B K hK u s (fun i => μ - u i * s i) hu hs
              have hsk := skewd du ds y hd1 hd2
              have hG : 2 * a * ∑ i, |du i * ds i| ≤ E u s := by
                have h1 : ∑ i, 2 * a * (|du i * ds i| + du i * ds i) ≤ E u s := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have h := gbound (u i) (s i) (du i) (ds i) (hu i) (hs i) (hus i)
                  rw [hd3 i] at h
                  linarith only [h]
                rw [← Finset.mul_sum, Finset.sum_add_distrib, hsk, add_zero] at h1
                exact h1
              have hgi : ∀ i, |du i * ds i| ≤ ∑ i, |du i * ds i| := fun i =>
                Finset.single_le_sum (f := fun i => |du i * ds i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
              have hG0 : 0 ≤ ∑ i, |du i * ds i| := Finset.sum_nonneg fun i _ => abs_nonneg _
              obtain ⟨G, hGdef⟩ : ∃ G, G = ∑ i, |du i * ds i| := ⟨_, rfl⟩
              rw [← hGdef] at hG hgi hG0
              have hG2 : ∑ i, (du i * ds i) ^ 2 ≤ G ^ 2 := by
                calc ∑ i, (du i * ds i) ^ 2 ≤ ∑ i, |du i * ds i| * G := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      rw [← sq_abs, pow_two]
                      exact mul_le_mul_of_nonneg_left (hgi i) (abs_nonneg _)
                  _ = G ^ 2 := by rw [← Finset.sum_mul, ← hGdef, pow_two]
              have hprod : ∀ t i, (u i + t * du i) * (s i + t * ds i)
                  = (1 - t) * (u i * s i) + t * (μ + t * (du i * ds i)) := by
                intro t i
                have : t * (u i * ds i + s i * du i) = t * (μ - u i * s i) := by rw [hd3 i]
                linarith only [this]
              have hlow : ∀ i t', 0 < t' → t' ≤ t → a ≤ (u i + t' * du i) * (s i + t' * ds i) := by
                intro i t' h0 h1
                rw [hprod]
                have k1 := neg_abs_le (du i * ds i)
                have k2 : t' * G ≤ t * G := mul_le_mul_of_nonneg_right h1 hG0
                have k3 : t * (2 * a * G) ≤ t * E0 := mul_le_mul_of_nonneg_left (hG.trans hEE) ht0.le
                have k4 : t * G ≤ μ - a := by
                  have : 2 * a * (t * G) ≤ 2 * a * (μ - a) := by linarith only [k3, ht2]
                  exact le_of_mul_le_mul_left this (mul_pos two_pos ha)
                have k5 : a ≤ μ + t' * (du i * ds i) := by
                  have h7 : -G ≤ du i * ds i := (neg_le_neg (hgi i)).trans k1
                  have h8 := mul_le_mul_of_nonneg_left h7 h0.le
                  linarith only [h8, k2, k4]
                have k6 := mul_le_mul_of_nonneg_left (hus i) (show 0 ≤ 1 - t' by linarith only [h1, ht1])
                have k7 := mul_le_mul_of_nonneg_left k5 h0.le
                linarith only [k6, k7]
              refine ⟨u + t • du, s + t • ds, ⟨?_, y0 + t • y, ?_⟩, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
              · rw [add_sub_right_comm, mulVec_add, hS1, mulVec_smul, hd1, smul_zero, add_zero]
              · rw [add_sub_right_comm u, add_sub_right_comm s, mulVec_add, mulVec_smul, mulVec_add Bᵀ,
                  mulVec_smul, hS2, hd2, smul_sub]
                abel
              · exact posstep (u i) (s i) (du i) (ds i) t (hu i) ht0
                  fun t' h0 h1 => lt_of_lt_of_le ha (hlow i t' h0 h1)
              · refine posstep (s i) (u i) (ds i) (du i) t (hs i) ht0
                  fun t' h0 h1 => ?_
                rw [mul_comm]
                exact lt_of_lt_of_le ha (hlow i t' h0 h1)
              · exact hlow i t ht0 le_rfl
              · have h1 : E (u + t • du) (s + t • ds) ≤ ∑ i, ((1 - 2 * t + 2 * t ^ 2) * (u i * s i - μ) ^ 2
                    + 2 * t ^ 2 * (du i * ds i) ^ 2) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  show ((u i + t * du i) * (s i + t * ds i) - μ) ^ 2 ≤ _
                  rw [hprod]
                  generalize du i * ds i = g
                  generalize u i * s i = e
                  have k5 : ((1 - t) * e + t * (μ + t * g) - μ) ^ 2 = (1 - t) ^ 2 * (e - μ) ^ 2
                    + t ^ 2 * (2 * ((1 - t) * ((e - μ) * g)) + t ^ 2 * g ^ 2) := by ring
                  have k6 : 2 * ((1 - t) * ((e - μ) * g)) ≤ (e - μ) ^ 2 + g ^ 2 := by
                    have k9 := sq_nonneg (e - μ - (1 - t) * g)
                    have : (1 - t) ^ 2 * g ^ 2 ≤ g ^ 2 := by
                      have h1 : (1 - t) ^ 2 ≤ 1 := by linarith only [mul_nonneg ht0.le (show 0 ≤ 2 - t by linarith only [ht1])]
                      linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg g)]
                    linarith only [k9, this]
                  have k7 : t ^ 2 * g ^ 2 ≤ g ^ 2 := by
                    have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le (by linarith only [ht1])
                    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg g)]
                  have k8 := mul_le_mul_of_nonneg_left (add_le_add k6 k7) (sq_nonneg t)
                  rw [k5]
                  linarith only [k8]
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
                have h2 : G ^ 2 ≤ E0 / (4 * a ^ 2) * E u s := by
                  have e1 : (2 * a * G) ^ 2 ≤ E0 * E u s := by
                    have : 0 ≤ 2 * a * G := mul_nonneg (mul_pos two_pos ha).le hG0
                    rw [pow_two]
                    exact mul_le_mul (hG.trans hEE) hG this hE0nn
                  have e2 : E0 / (4 * a ^ 2) * E u s = E0 * E u s / (4 * a ^ 2) := by ring
                  rw [e2, le_div_iff₀ (mul_pos four_pos (pow_pos ha 2))]
                  linarith only [e1]
                have h3 : 2 * t ^ 2 * ∑ i, (du i * ds i) ^ 2 ≤ 2 * t ^ 2 * (E0 / (4 * a ^ 2) * E u s) :=
                  mul_le_mul_of_nonneg_left (hG2.trans h2) (mul_nonneg two_pos.le (sq_nonneg t))
                have h4 : t * (t * (2 + E0 / (2 * a ^ 2))) * E u s ≤ t * 1 * E u s :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht3 ht0.le) (hEnn u s)
                have h5 : E0 / (2 * a ^ 2) = 2 * (E0 / (4 * a ^ 2)) := by
                  rw [← mul_div_assoc, show (4:ℝ) * a ^ 2 = 2 * (2 * a ^ 2) by ring,
                    mul_div_mul_left _ _ two_ne_zero]
                rw [h5] at h4
                have h6 : E u s = ∑ i, (u i * s i - μ) ^ 2 := rfl
                rw [← h6] at h1
                linarith only [h1, h3, h4]
            have iter : ∀ k : ℕ, ∃ u s, S u s ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < s i) ∧ (∀ i, a ≤ u i * s i) ∧
                  E u s ≤ (1 - t) ^ k * E0 := by
              intro k
              induction k with
              | zero => exact ⟨_, _, S0, fun _ => hμ, fun _ => hμ, fun _ => haμ2.le, by rw [pow_zero, one_mul, hE0]⟩
              | succ k ih =>
                obtain ⟨u, s, h1, h2, h3, h4, h5⟩ := ih
                have h6 : (1 - t) ^ k ≤ 1 := pow_le_one₀ (by linarith only [ht1]) (by linarith only [ht0])
                obtain ⟨u', s', g1, g2, g3, g4, g5⟩ := step u s h1 h2 h3 h4 (h5.trans (mul_le_of_le_one_left hE0nn h6))
                refine ⟨u', s', g1, g2, g3, g4, g5.trans ?_⟩
                rw [pow_succ]
                have : (1 - t) * E u s ≤ (1 - t) * ((1 - t) ^ k * E0) :=
                  mul_le_mul_of_nonneg_left h5 (by linarith only [ht1])
                exact this.trans (le_of_eq (by ring))
            let P : ℝ → (ι → ℝ) → (ι → ℝ) → Prop := fun ε u s => S u s ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < s i) ∧
              (∀ i, a ≤ u i * s i) ∧ ∀ i, |u i * s i - μ| ≤ ε
            have Pne : ∀ ε, 0 < ε → ∃ u s, P ε u s := by
              intro ε hε
              obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε ^ 2 / (E0 + 1) from div_pos (pow_pos hε 2) (by linarith only [hE0nn]))
                (show 1 - t < 1 by linarith only [ht0])
              obtain ⟨u, s, h1, h2, h3, h4, h5⟩ := iter k
              refine ⟨u, s, h1, h2, h3, h4, fun i => ?_⟩
              apply abs_le_of_sq_le_sq _ hε.le
              refine (hEi u s i).trans (h5.trans ?_)
              rw [lt_div_iff₀ (by linarith only [hE0nn])] at hk
              have : 0 ≤ (1 - t) ^ k := pow_nonneg (by linarith only [ht1]) k
              linarith only [hk, this]
            have Pmono : ∀ ε ε', ε ≤ ε' → ∀ u s, P ε u s → P ε' u s := by
              rintro ε ε' h u s ⟨h1, h2, h3, h4, h5⟩
              exact ⟨h1, h2, h3, h4, fun i => (h5 i).trans h⟩
            obtain ⟨R, hR, hRb⟩ : ∃ R : ℝ, 0 < R ∧ ∀ ε, ε ≤ μ → ∀ u s, P ε u s → ∀ i, u i ≤ R ∧ s i ≤ R := by
              have hnn : 0 ≤ ∑ _i : ι, (2 * μ + μ * μ) := Finset.sum_nonneg fun i _ => by positivity
              refine ⟨(∑ _i : ι, (2 * μ + μ * μ)) / μ + 1, add_pos_of_nonneg_of_pos (div_nonneg hnn hμ.le) one_pos, ?_⟩
              rintro ε hε u s ⟨h1, h2, h3, h4, h5⟩ i
              have hsk := Sdiff _ _ _ _ S0 h1
              have hsum : μ * ∑ i, (u i + s i) ≤ ∑ _i : ι, (2 * μ + μ * μ) := by
                have e : ∑ i, (u i * s i + μ * μ) = μ * ∑ i, (u i + s i) := by
                  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hsk]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  ring
                rw [← e]
                exact Finset.sum_le_sum fun i _ => by linarith only [(abs_le.1 (h5 i)).2, hε]
              have hb : u i + s i ≤ (∑ _i : ι, (2 * μ + μ * μ)) / μ := by
                have : u i + s i ≤ ∑ i, (u i + s i) :=
                  Finset.single_le_sum (f := fun i => u i + s i)
                    (fun i _ => add_nonneg (h2 i).le (h3 i).le) (Finset.mem_univ i)
                refine this.trans ?_
                rw [le_div_iff₀ hμ]; linarith only [hsum]
              have g2 := h2 i
              have g3 := h3 i
              constructor <;> linarith only [g2, g3, hb]
            have pair2 : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε x s x' s', 0 < ε → 0 < x → 0 < x' → 0 < s → 0 < s' →
                x ≤ R → x' ≤ R → s ≤ R → s' ≤ R → a ≤ x * s → a ≤ x' * s' → |x * s - μ| ≤ ε → |x' * s' - μ| ≤ ε →
                c * (x' - x) ^ 2 ≤ C * ε - (x' - x) * (s' - s) := by
              refine ⟨2 * R ^ 2 / (a / R) ^ 2, μ / R ^ 2, by positivity, by positivity, ?_⟩
              intro ε x s x' s' hε hx hx' hs hs' hxR hxR' hsR hsR' hxs hxs' he he'
              have key : x * x' * ((x' - x) * (s' - s)) + μ * (x' - x) ^ 2
                  = (x' - x) * (x * (x' * s' - μ) - x' * (x * s - μ)) := by ring
              have b1 : |x' - x| ≤ R := by rw [abs_le]; constructor <;> linarith only [hx, hx', hxR, hxR']
              have b2 : |x * (x' * s' - μ) - x' * (x * s - μ)| ≤ 2 * R * ε := by
                have c1 : |x * (x' * s' - μ)| ≤ R * ε := by
                  rw [abs_mul, abs_of_pos hx]
                  exact mul_le_mul hxR he' (abs_nonneg _) hR.le
                have c2 : |x' * (x * s - μ)| ≤ R * ε := by
                  rw [abs_mul, abs_of_pos hx']
                  exact mul_le_mul hxR' he (abs_nonneg _) hR.le
                rw [abs_le] at c1 c2 ⊢
                constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2]
              have b3 : (x' - x) * (x * (x' * s' - μ) - x' * (x * s - μ)) ≤ 2 * R ^ 2 * ε := by
                refine (le_abs_self _).trans ?_
                rw [abs_mul]
                refine (mul_le_mul b1 b2 (abs_nonneg _) hR.le).trans (le_of_eq (by ring))
              have d1 : a / R ≤ x := by rw [div_le_iff₀ hR]; exact hxs.trans (mul_le_mul_of_nonneg_left hsR hx.le)
              have d2 : a / R ≤ x' := by rw [div_le_iff₀ hR]; exact hxs'.trans (mul_le_mul_of_nonneg_left hsR' hx'.le)
              have hδ : 0 < a / R := div_pos ha hR
              have d3 : (a / R) ^ 2 ≤ x * x' := by rw [pow_two]; exact mul_le_mul d1 d2 hδ.le hx.le
              have d4 : x * x' ≤ R ^ 2 := by rw [pow_two]; exact mul_le_mul hxR hxR' hx'.le hR.le
              have f1 : 2 * R ^ 2 / (a / R) ^ 2 * (a / R) ^ 2 = 2 * R ^ 2 := div_mul_cancel₀ _ (by positivity)
              have f2 : μ / R ^ 2 * R ^ 2 = μ := div_mul_cancel₀ _ (by positivity)
              have hC : 0 < 2 * R ^ 2 / (a / R) ^ 2 := by positivity
              have hc : 0 < μ / R ^ 2 := by positivity
              generalize 2 * R ^ 2 / (a / R) ^ 2 = C at *
              generalize μ / R ^ 2 = c at *
              generalize hg : (x' - x) * (s' - s) = g at *
              by_contra hcon
              have hcon := not_le.1 hcon
              have hw : 0 < x * x' := mul_pos hx hx'
              have l1 := mul_lt_mul_of_pos_left hcon hw
              have l2 : (a / R) ^ 2 * (C * ε) ≤ x * x' * (C * ε) := mul_le_mul_of_nonneg_right d3 (by positivity)
              have l3 : x * x' * (c * (x' - x) ^ 2) ≤ R ^ 2 * (c * (x' - x) ^ 2) :=
                mul_le_mul_of_nonneg_right d4 (by positivity)
              have l4 : (a / R) ^ 2 * (C * ε) = 2 * R ^ 2 * ε := by rw [← f1]; ring
              have l5 : R ^ 2 * (c * (x' - x) ^ 2) = μ * (x' - x) ^ 2 := by rw [← f2]; ring
              linarith only [l1, l2, l3, l4, l5, key, b3]
            obtain ⟨C, c, hC, hc, pair2⟩ := pair2
            have diam : ∀ η, 0 < η → ∃ ε, 0 < ε ∧ ε ≤ μ ∧ ε ≤ η ∧ ∀ u s u' s', P ε u s → P ε u' s' →
                (∀ i, |u' i - u i| ≤ η) ∧ (∀ i, |s' i - s i| ≤ η) := by
              intro η hη
              have hN : 0 ≤ ∑ _i : ι, C := Finset.sum_nonneg fun _ _ => hC.le
              have hq : 0 < c * η ^ 2 / (∑ _i : ι, C + 1) := by positivity
              refine ⟨min (min μ η) (c * η ^ 2 / (∑ _i : ι, C + 1)), lt_min (lt_min hμ hη) hq,
                (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
              have hε0 : 0 < min (min μ η) (c * η ^ 2 / (∑ _i : ι, C + 1)) := lt_min (lt_min hμ hη) hq
              have hεμ : min (min μ η) (c * η ^ 2 / (∑ _i : ι, C + 1)) ≤ μ :=
                (min_le_left _ _).trans (min_le_left _ _)
              have hεc : min (min μ η) (c * η ^ 2 / (∑ _i : ι, C + 1)) ≤ c * η ^ 2 / (∑ _i : ι, C + 1) :=
                min_le_right _ _
              generalize min (min μ η) (c * η ^ 2 / (∑ _i : ι, C + 1)) = ε at *
              rw [le_div_iff₀ (add_pos_of_nonneg_of_pos hN one_pos)] at hεc
              intro u s u' s' hp hp'
              have hb := hRb ε hεμ u s hp
              have hb' := hRb ε hεμ u' s' hp'
              obtain ⟨h1, h2, h3, h4, h5⟩ := hp
              obtain ⟨h1', h2', h3', h4', h5'⟩ := hp'
              have hsk := Sdiff u s u' s' h1 h1'
              have fin : ∀ f : ι → ℝ, (∀ i, c * (f i) ^ 2 ≤ C * ε - (u' i - u i) * (s' i - s i)) →
                  ∀ i, |f i| ≤ η := by
                intro f hf i
                apply abs_le_of_sq_le_sq _ hη.le
                have k1 : c * (f i) ^ 2 ≤ ∑ i, c * (f i) ^ 2 :=
                  Finset.single_le_sum (f := fun i => c * (f i) ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
                have k2 : ∑ i, c * (f i) ^ 2 ≤ ∑ i, (C * ε - (u' i - u i) * (s' i - s i)) :=
                  Finset.sum_le_sum fun i _ => hf i
                rw [Finset.sum_sub_distrib, hsk, sub_zero, ← Finset.sum_mul] at k2
                have k3 : c * (f i) ^ 2 ≤ c * η ^ 2 := by linarith only [k1, k2, hεc, hε0]
                exact le_of_mul_le_mul_left k3 hc
              constructor
              · refine fin (fun i => u' i - u i) fun i => ?_
                exact pair2 ε (u i) (s i) (u' i) (s' i) hε0 (h2 i) (h2' i) (h3 i) (h3' i) (hb i).1 (hb' i).1
                  (hb i).2 (hb' i).2 (h4 i) (h4' i) (h5 i) (h5' i)
              · refine fin (fun i => s' i - s i) fun i => ?_
                have := pair2 ε (s i) (u i) (s' i) (u' i) hε0 (h3 i) (h3' i) (h2 i) (h2' i) (hb i).2 (hb' i).2
                  (hb i).1 (hb' i).1 (by rw [mul_comm]; exact h4 i) (by rw [mul_comm]; exact h4' i)
                  (by rw [mul_comm]; exact h5 i) (by rw [mul_comm]; exact h5' i)
                rw [mul_comm (u' i - u i)]
                exact this
            have limgen : ∀ f : (ι → ℝ) → (ι → ℝ) → ℝ, (∀ η, 0 < η → ∃ ε, 0 < ε ∧ ∀ u s u' s', P ε u s →
                P ε u' s' → |f u' s' - f u s| ≤ η) → ∃ L, ∀ η ε, 0 < ε → (∀ u s u' s', P ε u s →
                P ε u' s' → |f u' s' - f u s| ≤ η) → ∀ u s, P ε u s → |L - f u s| ≤ η := by
              intro f hf
              let X : Set ℝ := {x | ∃ ε, 0 < ε ∧ ∀ u s, P ε u s → x ≤ f u s}
              have hub : ∀ η ε, 0 < ε → (∀ u s u' s', P ε u s →
                P ε u' s' → |f u' s' - f u s| ≤ η) → ∀ u s, P ε u s → ∀ x ∈ X, x ≤ f u s + η := by
                rintro η ε hε h u s hp x ⟨ε', hε', hx⟩
                obtain ⟨u', s', hp'⟩ := Pne (min ε ε') (lt_min hε hε')
                have h1 := hx u' s' (Pmono _ _ (min_le_right _ _) _ _ hp')
                have h2 := h u s u' s' hp (Pmono _ _ (min_le_left _ _) _ _ hp')
                linarith only [h1, (abs_le.1 h2).2]
              have hmem : ∀ η ε, 0 < ε → (∀ u s u' s', P ε u s →
                P ε u' s' → |f u' s' - f u s| ≤ η) → ∀ u s, P ε u s → f u s - η ∈ X := by
                intro η ε hε h u s hp
                refine ⟨ε, hε, fun u' s' hp' => ?_⟩
                linarith only [(abs_le.1 (h u s u' s' hp hp')).1]
              refine ⟨sSup X, fun η ε hε h u s hp => ?_⟩
              have k1 : f u s - η ≤ sSup X := le_csSup ⟨_, hub η ε hε h u s hp⟩ (hmem η ε hε h u s hp)
              have k2 : sSup X ≤ f u s + η := csSup_le ⟨_, hmem η ε hε h u s hp⟩ (hub η ε hε h u s hp)
              rw [abs_le]; constructor <;> linarith only [k1, k2]
            have limu := fun i => limgen (fun u s => u i) (fun η hη => by
              obtain ⟨ε, h1, -, -, h2⟩ := diam η hη
              exact ⟨ε, h1, fun u s u' s' hp hp' => (h2 u s u' s' hp hp').1 i⟩)
            have lims := fun i => limgen (fun u s => s i) (fun η hη => by
              obtain ⟨ε, h1, -, -, h2⟩ := diam η hη
              exact ⟨ε, h1, fun u s u' s' hp hp' => (h2 u s u' s' hp hp').2 i⟩)
            choose U hU using limu
            choose V hV using lims
            have lim : ∀ η, 0 < η → ∃ u s, S u s ∧ (∀ i, 0 < u i) ∧ (∀ i, 0 < s i) ∧ (∀ i, u i ≤ R) ∧
                (∀ i, s i ≤ R) ∧ (∀ i, |u i * s i - μ| ≤ η) ∧ (∀ i, |U i - u i| ≤ η) ∧ ∀ i, |V i - s i| ≤ η := by
              intro η hη
              obtain ⟨ε, h1, h2, h3, h4⟩ := diam η hη
              obtain ⟨u, s, hp⟩ := Pne ε h1
              have hb := hRb ε h2 u s hp
              refine ⟨u, s, hp.1, hp.2.1, hp.2.2.1, fun i => (hb i).1, fun i => (hb i).2,
                fun i => (hp.2.2.2.2 i).trans h3, fun i => ?_, fun i => ?_⟩
              · exact hU i η ε h1 (fun u s u' s' hp hp' => (h4 u s u' s' hp hp').1 i) u s hp
              · exact hV i η ε h1 (fun u s u' s' hp hp' => (h4 u s u' s' hp hp').2 i) u s hp
            have small : ∀ x Q : ℝ, 0 ≤ Q → (∀ η, 0 < η → η ≤ 1 → |x| ≤ Q * η) → x = 0 := by
              intro x Q hQ h
              by_contra hx
              have hx' := abs_pos.2 hx
              have hq : 0 < |x| / (2 * (Q + 1)) := by positivity
              have h1 := h (min 1 (|x| / (2 * (Q + 1)))) (lt_min one_pos hq) (min_le_left _ _)
              have h2 : Q * min 1 (|x| / (2 * (Q + 1))) ≤ (Q + 1) * (|x| / (2 * (Q + 1))) :=
                mul_le_mul (by linarith only) (min_le_right _ _) (lt_min one_pos hq).le (by linarith only [hQ])
              have h3 : (Q + 1) * (|x| / (2 * (Q + 1))) = |x| / 2 := by
                have : Q + 1 ≠ 0 := by linarith only [hQ]
                field_simp
              linarith only [h1, h2, h3, hx']
            have lin : ∀ (α β : ι → ℝ) (k : ℝ), (∀ u s, S u s → α ⬝ᵥ u + β ⬝ᵥ s = k) →
                α ⬝ᵥ U + β ⬝ᵥ V = k := by
              intro α β k h
              rw [← sub_eq_zero]
              refine small _ (∑ i, (|α i| + |β i|)) (Finset.sum_nonneg fun i _ => by positivity) ?_
              intro η hη _
              obtain ⟨u, s, hS, -, -, -, -, -, h1, h2⟩ := lim η hη
              have e : α ⬝ᵥ U + β ⬝ᵥ V - k = ∑ i, (α i * (U i - u i) + β i * (V i - s i)) := by
                rw [← h u s hS]
                simp only [dotProduct]
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by ring
              rw [e, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, add_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left (h1 i) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (h2 i) (abs_nonneg _))
            have hUV : ∀ i, U i * V i = μ := by
              intro i
              rw [← sub_eq_zero]
              refine small _ (2 * R + 2) (by linarith only [hR]) ?_
              intro η hη hη1
              obtain ⟨u, s, -, hu, hs, huR, hsR, h0, h1, h2⟩ := lim η hη
              have e : U i * V i - μ = (U i - u i) * (V i - s i) + u i * (V i - s i) + s i * (U i - u i)
                + (u i * s i - μ) := by ring
              have k1 : |(U i - u i) * (V i - s i)| ≤ 1 * η := by
                rw [abs_mul]
                exact mul_le_mul ((h1 i).trans hη1) (h2 i) (abs_nonneg _) zero_le_one
              have k2 : |u i * (V i - s i)| ≤ R * η := by
                rw [abs_mul, abs_of_pos (hu i)]
                exact mul_le_mul (huR i) (h2 i) (abs_nonneg _) hR.le
              have k3 : |s i * (U i - u i)| ≤ R * η := by
                rw [abs_mul, abs_of_pos (hs i)]
                exact mul_le_mul (hsR i) (h1 i) (abs_nonneg _) hR.le
              have k4 := h0 i
              rw [e]
              rw [abs_le] at k1 k2 k3 k4 ⊢
              constructor <;> linarith only [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]
            have nn : ∀ x : ℝ, (∀ η, 0 < η → -η < x) → 0 ≤ x := by
              intro x h
              by_contra hc
              have hc := not_le.1 hc
              have := h (-x) (neg_pos.2 hc)
              linarith only [this]
            have hUpos : ∀ i, 0 < U i := by
              intro i
              refine lt_of_le_of_ne (nn _ fun η hη => ?_) ?_
              · obtain ⟨u, s, -, hu, hs, huR, hsR, h0, h1, h2⟩ := lim η hη
                linarith only [(abs_le.1 (h1 i)).1, hu i]
              · intro h
                have := hUV i
                rw [← h, zero_mul] at this
                exact hμ.ne this
            have hVpos : ∀ i, 0 < V i := by
              intro i
              refine lt_of_le_of_ne (nn _ fun η hη => ?_) ?_
              · obtain ⟨u, s, -, hu, hs, huR, hsR, h0, h1, h2⟩ := lim η hη
                linarith only [(abs_le.1 (h2 i)).1, hs i]
              · intro h
                have := hUV i
                rw [← h, mul_zero] at this
                exact hμ.ne this
            have hBU : B *ᵥ (U - fun _ => μ) = 0 := by
              funext j
              have := lin (B j) 0 (B j ⬝ᵥ fun _ => μ) (by
                intro u s hS
                have h := congrFun hS.1 j
                rw [zero_dotProduct, add_zero]
                have h' : B j ⬝ᵥ (u - fun _ => μ) = 0 := h
                rw [dotProduct_sub] at h'
                exact sub_eq_zero.1 h')
              rw [zero_dotProduct, add_zero] at this
              show B j ⬝ᵥ (U - fun _ => μ) = 0
              rw [dotProduct_sub, this, sub_self]
            obtain ⟨y, hy⟩ := fred ι (Fin m) (fun j => B j) Finset.univ
              (K *ᵥ (U - fun _ => μ) - (V - fun _ => μ)) (by
                intro d hd
                have hBd : B *ᵥ d = 0 := funext fun j => hd j (Finset.mem_univ j)
                have := lin (d ᵥ* K) (-d) ((d ᵥ* K) ⬝ᵥ (fun _ => μ) - d ⬝ᵥ fun _ => μ) (by
                  rintro u s ⟨-, y, h⟩
                  have h1 : d ⬝ᵥ (s - fun _ => μ) = d ⬝ᵥ (K *ᵥ (u - fun _ => μ)) := by
                    rw [h, dotProduct_sub, dotProduct_mulVec d Bᵀ, vecMul_transpose, hBd, zero_dotProduct, sub_zero]
                  rw [dotProduct_mulVec, dotProduct_sub, dotProduct_sub] at h1
                  rw [neg_dotProduct]
                  linarith only [h1])
                rw [neg_dotProduct] at this
                rw [dotProduct_comm, dotProduct_sub, dotProduct_mulVec, dotProduct_sub, dotProduct_sub]
                linarith only [this])
            refine ⟨U, V, y, hBU, ?_, hUpos, hVpos, hUV⟩
            funext k
            have h := hy k
            have e2 : (Bᵀ *ᵥ y) k = ∑ j, y j * B j k := by
              simp only [mulVec, dotProduct, transpose_apply]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [Pi.sub_apply, ← e2] at h
            rw [Pi.sub_apply (K *ᵥ (U - fun _ => μ))]
            linarith only [h]
          have hF : ∀ w : HLPPoint m n, HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) w ↔
              (A *ᵥ w.x - w.τ • b + w.θ • (b - A *ᵥ 1) = 0 ∧
               w.s = -(Aᵀ *ᵥ w.y) + w.τ • c - w.θ • (c - 1) ∧
               w.κ = b ⬝ᵥ w.y - c ⬝ᵥ w.x + (c ⬝ᵥ 1 + 1) * w.θ ∧
               -((b - A *ᵥ 1) ⬝ᵥ w.y) + (c - 1) ⬝ᵥ w.x - (c ⬝ᵥ 1 + 1) * w.τ = -(n:ℝ) - 1 ∧
               (∀ j, 0 < w.x j) ∧ 0 < w.τ ∧ (∀ j, 0 < w.s j) ∧ 0 < w.κ) := by
            intro w
            have e1 : (fun _ : Fin n => (1:ℝ)) = 1 := rfl
            have e0 : (fun _ : Fin m => (0:ℝ)) = 0 := rfl
            have hn : (1 : Fin n → ℝ) ⬝ᵥ 1 = n := by simp [dotProduct]
            simp only [HLPStrictlyFeasible, HLPFeasible, bBar, cBar, zBar, e1, e0, mulVec_zero, sub_zero,
              dotProduct_zero, hn]
            constructor
            · rintro ⟨⟨h1, h2, h3, h4, -, -, -, -⟩, h5, h6, h7, h8⟩
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
            · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
              exact ⟨⟨h1, h2, h3, h4, fun j => (h5 j).le, h6.le, fun j => (h7 j).le, h8.le⟩, h5, h6, h7, h8⟩
          have ident : ∀ (y : Fin m → ℝ) (x : Fin n → ℝ) (τ θ : ℝ),
              A *ᵥ x - τ • b + θ • (b - A *ᵥ 1) = 0 →
              x ⬝ᵥ (-(Aᵀ *ᵥ y) + τ • c - θ • (c - 1)) + τ * (b ⬝ᵥ y - c ⬝ᵥ x + (c ⬝ᵥ 1 + 1) * θ)
                = -θ * (-((b - A *ᵥ 1) ⬝ᵥ y) + (c - 1) ⬝ᵥ x - (c ⬝ᵥ 1 + 1) * τ) := by
            intro y x τ θ h
            have h2 : x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by rw [dotProduct_mulVec, vecMul_transpose]
            have hAx : A *ᵥ x = τ • b - θ • (b - A *ᵥ 1) := by
              rw [← sub_eq_zero, ← h]; abel
            have h3 : (A *ᵥ x) ⬝ᵥ y = τ * (b ⬝ᵥ y) - θ * ((b - A *ᵥ 1) ⬝ᵥ y) := by
              rw [hAx, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
            simp only [dotProduct_add, dotProduct_sub, dotProduct_neg, dotProduct_smul, smul_eq_mul, h2, h3,
              sub_dotProduct]
            rw [dotProduct_comm x c, dotProduct_comm x 1]
            ring
          have skew : ∀ (dy : Fin m → ℝ) (dx : Fin n → ℝ) (dτ : ℝ), A *ᵥ dx - dτ • b = 0 →
              dx ⬝ᵥ (-(Aᵀ *ᵥ dy) + dτ • c) + dτ * (b ⬝ᵥ dy - c ⬝ᵥ dx) = 0 := by
            intro dy dx dτ h
            have h2 : dx ⬝ᵥ (Aᵀ *ᵥ dy) = (A *ᵥ dx) ⬝ᵥ dy := by rw [dotProduct_mulVec, vecMul_transpose]
            have hAx : A *ᵥ dx = dτ • b := by rw [← sub_eq_zero, h]
            rw [dotProduct_add, dotProduct_neg, h2, hAx, dotProduct_smul, smul_dotProduct, smul_eq_mul,
              smul_eq_mul, dotProduct_comm dx c]
            ring
          have hθ : ∀ w : HLPPoint m n, HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) w →
              (∀ j, w.x j * w.s j = μ) → w.τ * w.κ = μ → w.θ = μ := by
            intro w hw hx ht
            obtain ⟨h1, h2, h3, h4, -⟩ := (hF w).1 hw
            have hi := ident w.y w.x w.τ w.θ h1
            rw [← h2, ← h3, h4, ht] at hi
            have hxs : w.x ⬝ᵥ w.s = n * μ := by simp [dotProduct, hx]
            rw [hxs] at hi
            have : ((n:ℝ) + 1) * (w.θ - μ) = 0 := by linarith
            rcases mul_eq_zero.1 this with h | h
            · have : (0:ℝ) ≤ n := Nat.cast_nonneg n
              linarith
            · linarith
          have pair : ∀ x s x' s' : ℝ, 0 < x → 0 < x' → x * s = μ → x' * s' = μ →
              (x' - x) * (s' - s) ≤ 0 ∧ ((x' - x) * (s' - s) = 0 → x' = x) := by
            intro x s x' s' hx hx' h h'
            have key : x * x' * ((x' - x) * (s' - s)) = -μ * (x' - x) ^ 2 := by
              have e : x * x' * ((x' - x) * (s' - s)) + μ * (x' - x) ^ 2
                  = (x' - x) * x * (x' * s' - μ) - (x' - x) * x' * (x * s - μ) := by ring
              rw [h, h', sub_self] at e
              simp only [mul_zero, sub_zero] at e
              linarith
            have hpos : 0 < x * x' := mul_pos hx hx'
            constructor
            · by_contra hc
              have hc := not_le.mp hc
              have := mul_pos hpos hc
              nlinarith [sq_nonneg (x' - x)]
            · intro h0
              rw [h0, mul_zero] at key
              have : (x' - x) ^ 2 = 0 := by
                have := mul_eq_zero.1 key.symm
                rcases this with h | h
                · linarith
                · exact h
              have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
              linarith
          have uniq : ∀ v w : HLPPoint m n,
              HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) v →
              (∀ j, v.x j * v.s j = μ) → v.τ * v.κ = μ →
              HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) w →
              (∀ j, w.x j * w.s j = μ) → w.τ * w.κ = μ →
              (v.x = w.x ∧ v.τ = w.τ ∧ v.θ = w.θ ∧ v.s = w.s ∧ v.κ = w.κ ∧
                  Aᵀ *ᵥ (v.y - w.y) = 0 ∧ b ⬝ᵥ (v.y - w.y) = 0) := by
            intro v w hv hvx hvt hw hwx hwt
            have hθv := hθ v hv hvx hvt
            have hθw := hθ w hw hwx hwt
            obtain ⟨h1v, h2v, h3v, -, hxv, hτv, hsv, hκv⟩ := (hF v).1 hv
            obtain ⟨h1w, h2w, h3w, -, hxw, hτw, hsw, hκw⟩ := (hF w).1 hw
            have hrow : A *ᵥ (v.x - w.x) - (v.τ - w.τ) • b = 0 := by
              calc A *ᵥ (v.x - w.x) - (v.τ - w.τ) • b
                  = (A *ᵥ v.x - v.τ • b + v.θ • (b - A *ᵥ 1)) - (A *ᵥ w.x - w.τ • b + w.θ • (b - A *ᵥ 1)) := by
                    rw [hθv, hθw, mulVec_sub, sub_smul]; abel
                _ = 0 := by rw [h1v, h1w, sub_zero]
            have hds : v.s - w.s = -(Aᵀ *ᵥ (v.y - w.y)) + (v.τ - w.τ) • c := by
              rw [h2v, h2w, hθv, hθw, mulVec_sub, sub_smul]; abel
            have hdk : v.κ - w.κ = b ⬝ᵥ (v.y - w.y) - c ⬝ᵥ (v.x - w.x) := by
              rw [h3v, h3w, hθv, hθw, dotProduct_sub, dotProduct_sub]; ring
            have hsk := skew (v.y - w.y) (v.x - w.x) (v.τ - w.τ) hrow
            rw [← hds, ← hdk] at hsk
            simp only [dotProduct, Pi.sub_apply] at hsk
            have hj : ∀ j, (v.x j - w.x j) * (v.s j - w.s j) ≤ 0 ∧
                ((v.x j - w.x j) * (v.s j - w.s j) = 0 → v.x j = w.x j) :=
              fun j => pair _ _ _ _ (hxw j) (hxv j) (hwx j) (hvx j)
            have ht := pair _ _ _ _ hτw hτv hwt hvt
            have hsum : ∑ j, (v.x j - w.x j) * (v.s j - w.s j) ≤ 0 :=
              Finset.sum_nonpos fun j _ => (hj j).1
            have ht0 : (v.τ - w.τ) * (v.κ - w.κ) = 0 := by linarith [ht.1]
            have hs0 : ∑ j, (v.x j - w.x j) * (v.s j - w.s j) = 0 := by linarith [ht.1]
            rw [Finset.sum_eq_zero_iff_of_nonpos (fun j _ => (hj j).1)] at hs0
            have hxe : v.x = w.x := funext fun j => (hj j).2 (hs0 j (Finset.mem_univ j))
            have hτe : v.τ = w.τ := ht.2 ht0
            have hse : v.s = w.s := by
              funext j
              have h1 := hvx j
              have h2 := hwx j
              rw [hxe] at h1
              exact mul_left_cancel₀ (hxw j).ne' (h1.trans h2.symm)
            have hκe : v.κ = w.κ := by
              have h1 := hvt
              rw [hτe] at h1
              exact mul_left_cancel₀ hτw.ne' (h1.trans hwt.symm)
            refine ⟨hxe, hτe, hθv.trans hθw.symm, hse, hκe, ?_, ?_⟩
            · rw [hse, hτe, sub_self, sub_self, zero_smul, add_zero] at hds
              exact neg_eq_zero.1 hds.symm
            · rw [hκe, hxe, sub_self, sub_self, dotProduct_zero, sub_zero] at hdk
              exact hdk.symm
          have conv : ∀ v w : HLPPoint m n,
              HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) w →
              (∀ j, w.x j * w.s j = μ) → w.τ * w.κ = μ →
              (v.x = w.x ∧ v.τ = w.τ ∧ v.θ = w.θ ∧ v.s = w.s ∧ v.κ = w.κ ∧
                  Aᵀ *ᵥ (v.y - w.y) = 0 ∧ b ⬝ᵥ (v.y - w.y) = 0) →
              (HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) v ∧
                  (∀ j, v.x j * v.s j = μ) ∧ v.τ * v.κ = μ) := by
            intro v w hw hwx hwt ⟨hx, hτ, hθ', hs, hκ, hA, hb⟩
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (hF w).1 hw
            have hA' : Aᵀ *ᵥ v.y = Aᵀ *ᵥ w.y := by rw [mulVec_sub, sub_eq_zero] at hA; exact hA
            have hb' : b ⬝ᵥ v.y = b ⬝ᵥ w.y := by rw [dotProduct_sub, sub_eq_zero] at hb; exact hb
            have hB : (b - A *ᵥ 1) ⬝ᵥ v.y = (b - A *ᵥ 1) ⬝ᵥ w.y := by
              have : (A *ᵥ 1) ⬝ᵥ (v.y - w.y) = 0 := by
                rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, zero_dotProduct]
              rw [← sub_eq_zero, ← dotProduct_sub, sub_dotProduct, hb, this, sub_zero]
            refine ⟨(hF v).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
            · rw [hx, hτ, hθ']; exact h1
            · rw [hs, hA', hτ, hθ']; exact h2
            · rw [hκ, hb', hx, hθ']; exact h3
            · rw [hB, hx, hτ]; exact h4
            · rw [hx]; exact h5
            · rw [hτ]; exact h6
            · rw [hs]; exact h7
            · rw [hκ]; exact h8
            · rw [hx, hs]; exact hwx
            · rw [hτ, hκ]; exact hwt
          have exist : ∃ w : HLPPoint m n, HLPStrictlyFeasible A b c (fun _ => 1) (fun _ => 0) (fun _ => 1) w ∧
              (∀ j, w.x j * w.s j = μ) ∧ w.τ * w.κ = μ := by
            let B : Matrix (Fin m) (Option (Fin n)) ℝ := fun j o => o.elim (-b j) (A j)
            let K : Matrix (Option (Fin n)) (Option (Fin n)) ℝ := fun o o' =>
              o.elim (o'.elim 0 (fun j => -c j)) (fun i => o'.elim (c i) (fun _ => 0))
            have hKn : ∀ v : Option (Fin n) → ℝ, (K *ᵥ v) none = -(c ⬝ᵥ fun i => v (some i)) := by
              intro v
              simp only [mulVec, dotProduct, Fintype.sum_option, K, Option.elim, zero_mul, zero_add, neg_mul,
                Finset.sum_neg_distrib]
            have hKs : ∀ (v : Option (Fin n) → ℝ) i, (K *ᵥ v) (some i) = c i * v none := by
              intro v i
              simp only [mulVec, dotProduct, Fintype.sum_option, K, Option.elim, zero_mul,
                Finset.sum_const_zero, add_zero]
            have hK : ∀ v, v ⬝ᵥ K *ᵥ v = 0 := by
              intro v
              have e : v ⬝ᵥ K *ᵥ v = v none * (K *ᵥ v) none + ∑ i, v (some i) * (K *ᵥ v) (some i) := by
                rw [dotProduct, Fintype.sum_option]
              rw [e, hKn]
              simp only [hKs, dotProduct]
              rw [mul_neg, Finset.mul_sum, neg_add_eq_zero]
              exact Finset.sum_congr rfl fun i _ => by ring
            obtain ⟨u, s, y, h1, h2, h3, h4, h5⟩ := core (Option (Fin n)) B K hK
            have r1 : A *ᵥ (fun i => u (some i)) - u none • b + μ • (b - A *ᵥ 1) = 0 := by
              funext j
              have h := congrFun h1 j
              simp only [mulVec, dotProduct, Fintype.sum_option, B, Option.elim, Pi.sub_apply, Pi.zero_apply,
                mul_sub, Finset.sum_sub_distrib] at h
              simp only [mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, Pi.one_apply, mul_one]
              rw [← Finset.sum_mul] at h
              linarith only [h]
            have r2 : (fun i => s (some i)) = -(Aᵀ *ᵥ y) + u none • c - μ • (c - 1) := by
              funext i
              have h := congrFun h2 (some i)
              rw [Pi.sub_apply, Pi.sub_apply, hKs] at h
              have e : (Bᵀ *ᵥ y) (some i) = (Aᵀ *ᵥ y) i := rfl
              rw [e, Pi.sub_apply] at h
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
                smul_eq_mul, Pi.one_apply]
              linarith only [h]
            have r3 : s none = b ⬝ᵥ y - c ⬝ᵥ (fun i => u (some i)) + (c ⬝ᵥ 1 + 1) * μ := by
              have h := congrFun h2 none
              rw [Pi.sub_apply, Pi.sub_apply, hKn] at h
              have e : (Bᵀ *ᵥ y) none = -(b ⬝ᵥ y) := by
                rw [← neg_dotProduct]; rfl
              rw [e] at h
              simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h
              rw [← Finset.sum_mul] at h
              simp only [dotProduct, Pi.one_apply, mul_one]
              linarith only [h]
            have r4 := ident y (fun i => u (some i)) (u none) μ r1
            rw [← r2, ← r3, h5 none] at r4
            have hxs : (fun i => u (some i)) ⬝ᵥ (fun i => s (some i)) = n * μ := by
              simp [dotProduct, h5]
            rw [hxs] at r4
            refine ⟨⟨y, fun i => u (some i), u none, μ, fun i => s (some i), s none⟩,
              (hF _).2 ⟨r1, r2, r3, ?_, fun j => h3 _, h3 _, fun j => h4 _, h4 _⟩, fun j => h5 _, h5 _⟩
            have r5 := mul_left_cancel₀ hμ.ne' ((by linarith only [r4] :
              μ * (-((b - A *ᵥ 1) ⬝ᵥ y) + (c - 1) ⬝ᵥ (fun i => u (some i)) - (c ⬝ᵥ 1 + 1) * u none)
                = μ * (-(n:ℝ) - 1)))
            exact r5
          obtain ⟨w, hw, hwx, hwt⟩ := exist
          refine ⟨⟨w, hw, hwx, hwt, fun v => ⟨fun ⟨hv, hvx, hvt⟩ => uniq v w hv hvx hvt hw hwx hwt,
            fun h => conv v w hw hwx hwt h⟩⟩, ?_⟩
          constructor
          · rintro ⟨w', -, huniq⟩ d hd1 hd2
            have hv := conv ⟨w.y + d, w.x, w.τ, w.θ, w.s, w.κ⟩ w hw hwx hwt
              ⟨rfl, rfl, rfl, rfl, rfl, by simpa using hd1, by simpa using hd2⟩
            have e1 := huniq _ hv
            have e2 := huniq w ⟨hw, hwx, hwt⟩
            have e3 := congrArg HLPPoint.y (e1.trans e2.symm)
            simpa using e3
          · intro hinj
            refine ⟨w, ⟨hw, hwx, hwt⟩, fun v hv => ?_⟩
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := uniq v w hv.1 hv.2.1 hv.2.2 hw hwx hwt
            have := hinj _ h6 h7
            rw [sub_eq_zero] at this
            cases v; cases w
            simp only [HLPPoint.mk.injEq]
            exact ⟨this, h1, h2, h3, h4, h5⟩
