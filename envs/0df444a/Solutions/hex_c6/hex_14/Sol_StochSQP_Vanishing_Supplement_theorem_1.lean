-- Prove2me | solution 1 for StochSQP.Vanishing.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:39:52.523525+00:00
-- url     : https://prove2.me/submissions/91524448-22c9-4022-99d8-ae43eb473fcd

import Mathlib
import Definitions.hex_d1.hex_17.Def_StochSQP_Vanishing_Supplement_Geometry
import Definitions.hex_73.hex_c9.Def_StochSQP_Vanishing_Supplement_Deterministic

open StochSQP
open StochSQP.Vanishing
open StochSQP.Vanishing.Supplement

open Filter
open scoped InnerProductSpace RealInnerProductSpace Topology
set_option maxHeartbeats 0

theorem solution
    {n m : ℕ} (P : Problem n m) (A : Params) (R : Run n m)
    (X : Set (E n)) (κH ζH : ℝ)
    (hA : A.Valid) (hP : Assumption1 P A.L A.Γ X)
    (hx : ∀ k, R.x k ∈ X) (hH : Assumption3 P R κH ζH)
    (hrun : IsRun P A R)
    (hdet : Deterministic P A R) (B : NullBases P R) :
    (EventualFullRank P R →
      PositiveMerit R ∧
      Tendsto (fun k => blockNorm (lagrangianNorm P R k) ‖P.c (R.x k)‖) atTop (nhds 0) ∧
      Tendsto (fun k => blockNorm (reducedNorm P R B k) ‖P.c (R.x k)‖) atTop (nhds 0)) ∧
    (¬ EventualFullRank P R →
      Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) ∧
      (PositiveMerit R →
        Tendsto (lagrangianNorm P R) atTop (nhds 0) ∧
        Tendsto (reducedNorm P R B) atTop (nhds 0))) := by
          have H : (∀ k : ℕ, merit P (R.x k) (R.τ k) - merit P (R.x k + R.α k • R.d k) (R.τ k) ≥
              A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k)) →
              (EventualFullRank P R → ConstantMerit R) →
              (Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) ∧
              (EventualFullRank P R → Tendsto (fun k => ‖P.c (R.x k)‖) atTop (nhds 0))) →
              (EventualFullRank P R →
              PositiveMerit R ∧
              Tendsto (fun k => blockNorm (lagrangianNorm P R k) ‖P.c (R.x k)‖) atTop (nhds 0) ∧
              Tendsto (fun k => blockNorm (reducedNorm P R B k) ‖P.c (R.x k)‖) atTop (nhds 0)) ∧
            (¬ EventualFullRank P R →
              Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) ∧
              (PositiveMerit R →
                Tendsto (lagrangianNorm P R) atTop (nhds 0) ∧
                Tendsto (reducedNorm P R B) atTop (nhds 0))) := by
            intro L18 L8 L20
            -- glue
            have hετ : 0 < A.ετ := hA.2.2.2.2.2.2.2.2.2.2.2.1
            have hετ1 : A.ετ < 1 := hA.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hτ₀ : 0 < A.τ₀ := hA.2.2.1
            -- τ dichotomy
            have hcd : ∀ k, 0 ≤ ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖ := by
              intro k
              obtain ⟨-, -, -, -, hcau, -, hJu, hd, -⟩ := hrun k
              have := hcau 0 ⟨le_refl _, hA.2.2.2.2.2.2.1.le⟩
              rw [hd, map_add, hJu, add_zero]
              simpa using this
            have hdich : ∀ k, R.τ k = prev R.τ A.τ₀ k ∨
                ∃ t : ℝ, 0 ≤ t ∧ R.τ k = min ((1 - A.ετ) * prev R.τ A.τ₀ k) t := by
              intro k
              obtain ⟨-, -, -, -, -, -, -, -, h0, h1, -⟩ := hrun k
              by_cases hd0 : R.d k = 0
              · exact Or.inl (h0 hd0).1
              · obtain ⟨⟨ha, hb⟩, -⟩ := h1 hd0
                rcases le_or_gt (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ) 0 with hs | hs
                · exact Or.inl (ha hs)
                · obtain ⟨hb1, hb2⟩ := hb hs
                  rcases le_or_gt (prev R.τ A.τ₀ k) ((1 - A.σ) * (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) /
                    (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ)) with hpt | hpt
                  · exact Or.inl (hb1 hpt)
                  · right
                    refine ⟨_, ?_, hb2 hpt⟩
                    apply div_nonneg _ hs.le
                    exact mul_nonneg (by linarith [hA.2.2.2.2.2.2.2.2.2.2.1]) (hcd k)
            have hnn : ∀ k, 0 ≤ R.τ k := by
              intro k
              induction k with
              | zero =>
                rcases hdich 0 with h | ⟨t, ht, h⟩
                · rw [h]; exact hτ₀.le
                · rw [h]; exact le_min (mul_nonneg (by linarith) hτ₀.le) ht
              | succ k ih =>
                rcases hdich (k+1) with h | ⟨t, ht, h⟩
                · rw [h]; exact ih
                · rw [h]; exact le_min (mul_nonneg (by linarith) ih) ht
            have hprev_nn : ∀ k, 0 ≤ prev R.τ A.τ₀ k := by
              intro k; cases k with
              | zero => exact hτ₀.le
              | succ k => exact hnn k
            have hdich' : ∀ k, R.τ k = prev R.τ A.τ₀ k ∨ R.τ k ≤ (1 - A.ετ) * prev R.τ A.τ₀ k := by
              intro k
              rcases hdich k with h | ⟨t, ht, h⟩
              · exact Or.inl h
              · exact Or.inr (h ▸ min_le_left _ _)
            have hmono : ∀ k, R.τ (k+1) ≤ R.τ k := by
              intro k
              rcases hdich' (k+1) with h | h
              · rw [h]; rfl
              · calc R.τ (k+1) ≤ (1 - A.ετ) * R.τ k := h
                  _ ≤ R.τ k := by have := mul_nonneg hετ.le (hnn k); linarith
            have hanti : Antitone R.τ := antitone_nat_of_succ_le hmono
            -- PositiveMerit → ConstantMerit
            have hPC : PositiveMerit R → ConstantMerit R := by
              rintro ⟨t0, ht0, hle⟩
              have hbdd : BddBelow (Set.range R.τ) := ⟨t0, by rintro _ ⟨k, rfl⟩; exact hle k⟩
              have hlim := tendsto_atTop_ciInf hanti hbdd
              set Lτ := ⨅ k, R.τ k with hLτ
              have hL0 : t0 ≤ Lτ := le_ciInf hle
              have hLle : ∀ k, Lτ ≤ R.τ k := fun k => ciInf_le hbdd k
              have hlt : Lτ < Lτ / (1 - A.ετ) := by
                rw [lt_div_iff₀ (by linarith)]
                have := mul_pos hετ (lt_of_lt_of_le ht0 hL0); linarith
              obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hlt))
              have hconst : ∀ j, R.τ (K + j) = R.τ K := by
                intro j
                induction j with
                | zero => rfl
                | succ j ih =>
                  rcases hdich' (K + j + 1) with h | h
                  · rw [← ih]; exact h
                  · exfalso
                    have h1 : R.τ (K + j) < Lτ / (1 - A.ετ) := hK _ (by omega)
                    have h2 : (1 - A.ετ) * R.τ (K + j) < Lτ := by
                      rw [lt_div_iff₀ (by linarith)] at h1; linarith
                    have h3 := hLle (K + j + 1)
                    change R.τ (K + j + 1) ≤ (1 - A.ετ) * R.τ (K + j) at h
                    linarith
              refine ⟨K, R.τ K, lt_of_lt_of_le ht0 (hle K), fun k hk => ?_⟩
              obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
              exact hconst j
            have hCP : ConstantMerit R → PositiveMerit R := by
              rintro ⟨K, t, ht, hK⟩
              refine ⟨t, ht, fun k => ?_⟩
              rcases le_total k K with h | h
              · rw [← hK K le_rfl]; exact hanti h
              · rw [hK k h]
            have L21 : ConstantMerit R → Tendsto (fun k => ‖R.d k‖) atTop (nhds 0) := by
              intro hτc
              obtain ⟨τl, hτl, hτlow⟩ := hCP hτc
              obtain ⟨K, τs, hτs, hK⟩ := hτc
              obtain ⟨hL, hΓ, hτ₀', hχ₀, hζ₀, hξ₀, hω, hεv, hεv1, hσ, hσ1, hετ', hετ1', hεχ, hεζ, hεζ1,
                hεξ, hεξ1, hη, hη1, hθ⟩ := hA
              obtain ⟨hXo, hXc, hmn, hfC, hcC, hfU, hfL, hLf, hgB, hcB, hLJ, hJB⟩ := hP
              obtain ⟨κc0, hκc0⟩ := isBounded_iff_forall_norm_le.1 hcB
              obtain ⟨κJ0, hκJ0⟩ := isBounded_iff_forall_norm_le.1 hJB
              set κc := max κc0 1 with hκc
              set κJ := max κJ0 1 with hκJ
              have hκc1 : 1 ≤ κc := le_max_right _ _
              have hκJ1 : 1 ≤ κJ := le_max_right _ _
              have hcbd : ∀ k, ‖P.c (R.x k)‖ ≤ κc := fun k =>
                (hκc0 _ ⟨_, hx k, rfl⟩).trans (le_max_left _ _)
              have hJbd : ∀ k, ‖P.J (R.x k)‖ ≤ κJ := fun k =>
                (hκJ0 _ ⟨_, hx k, rfl⟩).trans (le_max_left _ _)
              -- Cauchy decrease
              set a := min A.ω (1 / κJ ^ 2) with ha
              have ha0 : 0 < a := lt_min hω (by positivity)
              have haω : a ≤ A.ω := min_le_left _ _
              have haJ : a * κJ ^ 2 ≤ 1 := by
                have : a ≤ 1 / κJ ^ 2 := min_le_right _ _
                rw [le_div_iff₀ (by positivity)] at this; linarith
              set c1 := A.εv * a / (2 * κc * A.ω ^ 2) with hc1
              have hc1pos : 0 < c1 := by positivity
              have hcau : ∀ k, c1 * ‖R.v k‖ ^ 2 ≤ ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.v k)‖ := by
                intro k
                obtain ⟨-, -, -, hvb, hcc, -⟩ := hrun k
                have h1 := hcc a ⟨ha0.le, haω⟩
                set c := P.c (R.x k)
                set J := P.J (R.x k)
                set G := ‖P.Jt (R.x k) c‖
                have hinner : ⟪c, J (P.Jt (R.x k) c)⟫_ℝ = G ^ 2 := by
                  unfold Problem.Jt
                  rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
                  rfl
                have hJJ : ‖J (P.Jt (R.x k) c)‖ ≤ κJ * G :=
                  (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hJbd k) (norm_nonneg _))
                set t' := ‖c + a • J (-(P.Jt (R.x k) c))‖
                have ht'sq : t' ^ 2 ≤ ‖c‖ ^ 2 - a * G ^ 2 := by
                  have : t' ^ 2 = ‖c‖ ^ 2 - 2 * a * ⟪c, J (P.Jt (R.x k) c)⟫_ℝ +
                      a ^ 2 * ‖J (P.Jt (R.x k) c)‖ ^ 2 := by
                    simp only [t', map_neg, smul_neg, ← sub_eq_add_neg]
                    rw [@norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
                      abs_of_pos ha0]
                    ring
                  rw [this, hinner]
                  have hq : ‖J (P.Jt (R.x k) c)‖ ^ 2 ≤ κJ ^ 2 * G ^ 2 := by
                    have h0 : 0 ≤ ‖J (P.Jt (R.x k) c)‖ := norm_nonneg _
                    rw [← mul_pow]; exact pow_le_pow_left₀ h0 hJJ 2
                  have hq2 := mul_le_mul_of_nonneg_left hq (sq_nonneg a)
                  have hq3 : a ^ 2 * (κJ ^ 2 * G ^ 2) = (a * κJ ^ 2) * (a * G ^ 2) := by ring
                  have hq4 : (a * κJ ^ 2) * (a * G ^ 2) ≤ 1 * (a * G ^ 2) :=
                    mul_le_mul_of_nonneg_right haJ (mul_nonneg ha0.le (sq_nonneg G))
                  linarith
                have ht'0 : 0 ≤ t' := norm_nonneg _
                have hs0 : 0 ≤ ‖c‖ := norm_nonneg _
                have hsκ : ‖c‖ ≤ κc := hcbd k
                have hts : t' ≤ ‖c‖ :=
                  (pow_le_pow_iff_left₀ ht'0 hs0 two_ne_zero).1
                    (by linarith [mul_nonneg ha0.le (sq_nonneg G)])
                have hdiff : a * G ^ 2 ≤ 2 * κc * (‖c‖ - t') := by
                  have e : ‖c‖ ^ 2 - t' ^ 2 = (‖c‖ - t') * (‖c‖ + t') := by ring
                  have e2 : (‖c‖ - t') * (‖c‖ + t') ≤ (‖c‖ - t') * (2 * κc) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                  linarith
                have hv2 : ‖R.v k‖ ^ 2 ≤ A.ω ^ 2 * G ^ 2 := by
                  have := hvb; have h0 := norm_nonneg (R.v k)
                  rw [← mul_pow]; exact pow_le_pow_left₀ h0 this 2
                -- c1 * ‖v‖² ≤ εv a G² /(2κc) ≤ εv (‖c‖ - t') ≤ RHS
                have step : c1 * ‖R.v k‖ ^ 2 ≤ A.εv * (‖c‖ - t') := by
                  rw [hc1]
                  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                  have : A.εv * a * ‖R.v k‖ ^ 2 ≤ A.εv * a * (A.ω ^ 2 * G ^ 2) :=
                    mul_le_mul_of_nonneg_left hv2 (by positivity)
                  have h2 : A.εv * a * (A.ω ^ 2 * G ^ 2) = A.εv * A.ω ^ 2 * (a * G ^ 2) := by ring
                  have h3 : A.εv * A.ω ^ 2 * (a * G ^ 2) ≤ A.εv * A.ω ^ 2 * (2 * κc * (‖c‖ - t')) :=
                    mul_le_mul_of_nonneg_left hdiff (by positivity)
                  have h4 : A.εv * A.ω ^ 2 * (2 * κc * (‖c‖ - t')) =
                    A.εv * (‖c‖ - t') * (2 * κc * A.ω ^ 2) := by ring
                  linarith
                exact step.trans h1
              have hτup : ∀ k, R.τ k ≤ A.τ₀ := by
                intro k
                have h0 : R.τ 0 ≤ A.τ₀ := by
                  rcases hdich' 0 with h | h
                  · rw [h]; rfl
                  · have : R.τ 0 ≤ (1 - A.ετ) * A.τ₀ := h
                    have := mul_nonneg hετ.le hτ₀.le; linarith
                exact (hanti (Nat.zero_le k)).trans h0
              have hΔ : ∀ k, R.d k ≠ 0 → R.τ k * (ζH * ‖R.u k‖ ^ 2) + A.σ * (c1 * ‖R.v k‖ ^ 2) ≤
                  deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
                intro k hd0
                obtain ⟨-, -, -, -, -, -, hJu, hd, -, h1, -⟩ := hrun k
                obtain ⟨⟨ha', hb'⟩, -⟩ := h1 hd0
                have hD : ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖ =
                    ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.v k)‖ := by
                  rw [hd, map_add, hJu, add_zero]
                have hu : ζH * ‖R.u k‖ ^ 2 ≤ ⟪R.u k, R.H k (R.u k)⟫_ℝ :=
                  (hH.2.2 k).2.2 _ (LinearMap.mem_ker.2 hJu)
                have hexp := mul_add (R.τ k) ⟪R.g k, R.d k⟫_ℝ ⟪R.u k, R.H k (R.u k)⟫_ℝ
                have h1σ : 0 ≤ (1 - A.σ) * (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) :=
                  mul_nonneg (by linarith) (hcd k)
                have key : R.τ k * ⟪R.u k, R.H k (R.u k)⟫_ℝ -
                    (1 - A.σ) * (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) ≤
                    -(R.τ k * ⟪R.g k, R.d k⟫_ℝ) := by
                  rcases le_or_gt (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ) 0 with hs | hs
                  · have := mul_nonpos_of_nonneg_of_nonpos (hnn k) hs
                    linarith
                  · have hτt : R.τ k ≤ (1 - A.σ) * (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) /
                        (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ) := by
                      rcases le_or_gt (prev R.τ A.τ₀ k) ((1 - A.σ) * (‖P.c (R.x k)‖ -
                        ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) /
                        (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ)) with hpt | hpt
                      · rw [(hb' hs).1 hpt]; exact hpt
                      · rw [(hb' hs).2 hpt]; exact min_le_right _ _
                    have := (le_div_iff₀ hs).1 hτt
                    linarith
                have e1 := mul_le_mul_of_nonneg_left hu (hnn k)
                have e2 := mul_le_mul_of_nonneg_left (hcau k) hσ.le
                unfold deltaL
                rw [neg_mul]
                rw [hD] at key h1σ
                linarith
              obtain ⟨κ1, hκ1⟩ : ∃ κ1 : ℝ, κ1 = min (τl * ζH) (A.σ * c1) := ⟨_, rfl⟩
              have hκ1pos : 0 < κ1 := hκ1 ▸ lt_min (mul_pos hτl hH.2.1) (mul_pos hσ hc1pos)
              have hΔd : ∀ k, R.d k ≠ 0 → κ1 / 2 * ‖R.d k‖ ^ 2 ≤
                  deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
                intro k hd0
                have h := hΔ k hd0
                obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := hrun k
                have hdn : ‖R.d k‖ ≤ ‖R.v k‖ + ‖R.u k‖ := by rw [hd]; exact norm_add_le _ _
                have hd2 : ‖R.d k‖ ^ 2 ≤ 2 * (‖R.u k‖ ^ 2 + ‖R.v k‖ ^ 2) := by
                  have h0 := norm_nonneg (R.d k)
                  have h3 : ‖R.d k‖ ^ 2 ≤ (‖R.v k‖ + ‖R.u k‖) ^ 2 := pow_le_pow_left₀ h0 hdn 2
                  have e : 2 * (‖R.u k‖ ^ 2 + ‖R.v k‖ ^ 2) - (‖R.v k‖ + ‖R.u k‖) ^ 2 =
                    (‖R.v k‖ - ‖R.u k‖) ^ 2 := by ring
                  linarith [sq_nonneg (‖R.v k‖ - ‖R.u k‖)]
                have hk1 : κ1 ≤ R.τ k * ζH := (hκ1 ▸ min_le_left _ _ : κ1 ≤ τl * ζH).trans
                  (mul_le_mul_of_nonneg_right (hτlow k) hH.2.1.le)
                have hk2 : κ1 ≤ A.σ * c1 := hκ1 ▸ min_le_right _ _
                have f1 := mul_le_mul_of_nonneg_right hk1 (sq_nonneg ‖R.u k‖)
                have f2 := mul_le_mul_of_nonneg_right hk2 (sq_nonneg ‖R.v k‖)
                have f3 := mul_le_mul_of_nonneg_left hd2 hκ1pos.le
                have : R.τ k * (ζH * ‖R.u k‖ ^ 2) + A.σ * (c1 * ‖R.v k‖ ^ 2) =
                  R.τ k * ζH * ‖R.u k‖ ^ 2 + A.σ * c1 * ‖R.v k‖ ^ 2 := by ring
                linarith
              obtain ⟨κ2, hκ2⟩ : ∃ κ2 : ℝ, κ2 = κ1 / (2 * max A.τ₀ 1) := ⟨_, rfl⟩
              have hmax1 : 1 ≤ max A.τ₀ 1 := le_max_right _ _
              have hκ2pos : 0 < κ2 := by rw [hκ2]; positivity
              have hTr : ∀ k, R.d k ≠ 0 → κ2 ≤ xiTrial P R k := by
                intro k hd0
                have hdpos : 0 < ‖R.d k‖ ^ 2 := by positivity
                have h := hΔd k hd0
                have hτpos : 0 < R.τ k := lt_of_lt_of_le hτl (hτlow k)
                have hκ2le : κ2 * max A.τ₀ 1 = κ1 / 2 := by
                  rw [hκ2]; field_simp
                unfold xiTrial
                split_ifs
                · rw [le_div_iff₀ (mul_pos hτpos hdpos)]
                  have : κ2 * R.τ k ≤ κ1 / 2 := by
                    rw [← hκ2le]
                    exact mul_le_mul_of_nonneg_left ((hτup k).trans (le_max_left _ _)) hκ2pos.le
                  have h2 := mul_le_mul_of_nonneg_right this hdpos.le
                  rw [← mul_assoc]; linarith
                · rw [le_div_iff₀ hdpos]
                  have : κ2 ≤ κ1 / 2 := by
                    rw [← hκ2le]; exact le_mul_of_one_le_right hκ2pos.le hmax1
                  have h2 := mul_le_mul_of_nonneg_right this hdpos.le
                  linarith
              obtain ⟨ξm, hξm⟩ : ∃ ξm : ℝ, ξm = min A.ξ₀ ((1 - A.εξ) * κ2) := ⟨_, rfl⟩
              have hξmpos : 0 < ξm := hξm ▸ lt_min hξ₀ (mul_pos (by linarith) hκ2pos)
              have hξstep : ∀ k, ξm ≤ prev R.ξ A.ξ₀ k → ξm ≤ R.ξ k := by
                intro k hp
                obtain ⟨-, -, -, -, -, -, -, -, h0, h1, -⟩ := hrun k
                by_cases hd0 : R.d k = 0
                · rw [(h0 hd0).2.2.2.1]; exact hp
                · obtain ⟨-, -, ⟨hx1, hx2⟩, -⟩ := h1 hd0
                  rcases le_or_gt (prev R.ξ A.ξ₀ k) (xiTrial P R k) with h | h
                  · rw [hx1 h]; exact hp
                  · rw [hx2 h]
                    have ht := hTr k hd0
                    apply le_min
                    · have : (1 - A.εξ) * κ2 ≤ (1 - A.εξ) * prev R.ξ A.ξ₀ k :=
                        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                      exact (hξm ▸ min_le_right _ _ : ξm ≤ (1 - A.εξ) * κ2).trans this
                    · have : (1 - A.εξ) * κ2 ≤ κ2 := by
                        have := mul_nonneg hεξ.le hκ2pos.le; linarith
                      exact (hξm ▸ min_le_right _ _ : ξm ≤ (1 - A.εξ) * κ2).trans (this.trans ht)
              have hξlow : ∀ k, ξm ≤ R.ξ k := by
                intro k
                induction k with
                | zero => exact hξstep 0 (hξm ▸ min_le_left _ _)
                | succ k ih => exact hξstep (k+1) ih
              obtain ⟨β, ⟨hβ0, hβ1, -, -⟩, hβk⟩ := hdet.2
              obtain ⟨αm, hαm⟩ : ∃ αm : ℝ, αm = 2 * (1 - A.η) * β * (ξm * min τl 1) / (A.τ₀ * A.L + A.Γ) :=
                ⟨_, rfl⟩
              have hαmpos : 0 < αm := by
                rw [hαm]
                have : 0 < 1 - A.η := by linarith
                have : 0 < min τl 1 := lt_min hτl one_pos
                positivity
              have hα : ∀ k, R.d k ≠ 0 → αm ≤ R.α k := by
                intro k hd0
                obtain ⟨-, -, -, -, -, -, -, -, -, h1, -⟩ := hrun k
                obtain ⟨-, -, -, hal⟩ := h1 hd0
                unfold alphaRule at hal
                rw [hal]
                unfold proj
                refine le_trans ?_ (le_max_left _ _)
                have hτpos : 0 < R.τ k := lt_of_lt_of_le hτl (hτlow k)
                have hden : R.τ k * A.L + A.Γ ≤ A.τ₀ * A.L + A.Γ := by
                  have := mul_le_mul_of_nonneg_right (hτup k) hL.le
                  linarith
                have hden0 : 0 < R.τ k * A.L + A.Γ := by positivity
                have hη' : 0 < 1 - A.η := by linarith
                have hmin1 : min τl 1 ≤ R.τ k := (min_le_left _ _).trans (hτlow k)
                have hmin2 : min τl 1 ≤ 1 := min_le_right _ _
                have hmin0 : 0 < min τl 1 := lt_min hτl one_pos
                have hξk := hξlow k
                have hξpos : 0 < R.ξ k := lt_of_lt_of_le hξmpos hξk
                have hc0 : 0 < 2 * (1 - A.η) * β := mul_pos (mul_pos two_pos hη') hβ0
                unfold projLo
                rw [hβk k]
                split_ifs
                · rw [hαm]
                  apply div_le_div₀ (mul_pos (mul_pos hc0 hξpos) hτpos).le _ hden0 hden
                  have : ξm * min τl 1 ≤ R.ξ k * R.τ k :=
                    mul_le_mul hξk hmin1 hmin0.le (by linarith)
                  have h2 : 0 ≤ 2 * (1 - A.η) * β := hc0.le
                  have := mul_le_mul_of_nonneg_left this h2
                  linarith [this]
                · rw [hαm]
                  apply div_le_div₀ (mul_pos hc0 hξpos).le _ hden0 hden
                  have : ξm * min τl 1 ≤ R.ξ k := by
                    have := mul_le_mul_of_nonneg_left hmin2 hξmpos.le
                    linarith
                  have h2 : 0 ≤ 2 * (1 - A.η) * β := hc0.le
                  have := mul_le_mul_of_nonneg_left this h2
                  linarith [this]
              obtain ⟨c3, hc3⟩ : ∃ c3 : ℝ, c3 = A.η * αm * (κ1 / 2) := ⟨_, rfl⟩
              have hc3pos : 0 < c3 := by rw [hc3]; positivity
              have hstep : ∀ k, c3 * ‖R.d k‖ ^ 2 ≤ A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
                intro k
                by_cases hd0 : R.d k = 0
                · simp [hd0, deltaL]
                · have h1 := hα k hd0
                  have h2 := hΔd k hd0
                  have h3 : 0 ≤ κ1 / 2 * ‖R.d k‖ ^ 2 := by positivity
                  have h4 : αm * (κ1 / 2 * ‖R.d k‖ ^ 2) ≤ R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) :=
                    mul_le_mul h1 h2 h3 (by linarith)
                  have h5 := mul_le_mul_of_nonneg_left h4 hη.le
                  have e1 : A.η * αm * (κ1 / 2) * ‖R.d k‖ ^ 2 = A.η * (αm * (κ1 / 2 * ‖R.d k‖ ^ 2)) := by
                    ring
                  have e2 : A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) =
                    A.η * (R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k)) := by ring
                  rw [hc3, e1, e2]; exact h5
              obtain ⟨fm, hfm⟩ := hfL
              have hMlow : ∀ k, τs * fm ≤ merit P (R.x k) τs := by
                intro k; unfold merit
                have h1 : fm ≤ P.f (R.x k) := hfm (Set.mem_image_of_mem P.f (hx k))
                have h2 := mul_le_mul_of_nonneg_left h1 hτs.le
                linarith [norm_nonneg (P.c (R.x k))]
              have hdec : ∀ j, c3 * ‖R.d (j + K)‖ ^ 2 ≤
                  merit P (R.x (j + K)) τs - merit P (R.x (j + 1 + K)) τs := by
                intro j
                have h1 := L18 (j + K)
                have h2 := hstep (j + K)
                rw [hK (j + K) (Nat.le_add_left K j)] at h1 h2
                obtain ⟨-, -, -, -, -, -, -, -, -, -, hx1⟩ := hrun (j + K)
                have e : j + 1 + K = j + K + 1 := by omega
                rw [e, hx1]; linarith
              have hNanti : Antitone (fun j => merit P (R.x (j + K)) τs) := by
                apply antitone_nat_of_succ_le
                intro j
                have h1 := hdec j
                have h2 := mul_nonneg hc3pos.le (sq_nonneg ‖R.d (j + K)‖)
                show merit P (R.x (j + 1 + K)) τs ≤ merit P (R.x (j + K)) τs
                linarith
              have hNb : BddBelow (Set.range fun j => merit P (R.x (j + K)) τs) :=
                ⟨τs * fm, by rintro _ ⟨j, rfl⟩; exact hMlow _⟩
              have hlim := tendsto_atTop_ciInf hNanti hNb
              have hlim1 := hlim.comp (tendsto_add_atTop_nat 1)
              have hdiff0 := hlim.sub hlim1
              rw [sub_self] at hdiff0
              have hdiff : Tendsto (fun j => (merit P (R.x (j + K)) τs - merit P (R.x (j + 1 + K)) τs) / c3)
                  atTop (nhds 0) := by
                have := hdiff0.div_const c3
                rw [zero_div] at this
                exact this
              have hsq : Tendsto (fun j => ‖R.d (j + K)‖ ^ 2) atTop (nhds 0) := by
                refine squeeze_zero (fun j => sq_nonneg _) (fun j => ?_) hdiff
                rw [le_div_iff₀ hc3pos]
                have := hdec j
                linarith
              have hn : Tendsto (fun j => ‖R.d (j + K)‖) atTop (nhds 0) := by
                have := hsq.sqrt
                rw [Real.sqrt_zero] at this
                refine this.congr (fun j => ?_)
                exact Real.sqrt_sq (norm_nonneg _)
              exact (tendsto_add_atTop_iff_nat K).1 hn
            -- norms
            obtain ⟨hκH, hζH, hHk⟩ := hH
            have hlag : ∀ k, lagrangianNorm P R k ≤ κH * ‖R.d k‖ := by
              intro k
              obtain ⟨-, -, -, -, -, hsys, -, hd, -⟩ := hrun k
              have : P.grad (R.x k) + P.Jt (R.x k) (R.y k) = -(R.H k (R.d k)) := by
                rw [hd, map_add, ← hdet.1 k]
                have := hsys
                rw [eq_neg_iff_add_eq_zero] at this ⊢
                rw [← this]; abel
              unfold lagrangianNorm
              rw [this, norm_neg]
              exact (R.H k).le_opNorm (R.d k) |>.trans
                (mul_le_mul_of_nonneg_right (hHk k).2.1 (norm_nonneg _))
            have hred : ∀ k, reducedNorm P R B k ≤ lagrangianNorm P R k := by
              intro k
              unfold reducedNorm lagrangianNorm
              set Zc := (B.Z k).toContinuousLinearMap
              have hz : ContinuousLinearMap.adjoint Zc (P.Jt (R.x k) (R.y k)) = 0 := by
                apply ext_inner_right ℝ
                intro w
                rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
                unfold Problem.Jt
                rw [ContinuousLinearMap.adjoint_inner_left]
                have hmem : (B.Z k) w ∈ LinearMap.ker (P.J (R.x k) : E n →ₗ[ℝ] E m) := by
                  rw [← B.spans k]; exact ⟨w, rfl⟩
                rw [LinearMap.mem_ker] at hmem
                change ⟪R.y k, P.J (R.x k) ((B.Z k) w)⟫_ℝ = 0
                have : P.J (R.x k) ((B.Z k) w) = 0 := hmem
                rw [this, inner_zero_right]
              have heq : ContinuousLinearMap.adjoint Zc (P.grad (R.x k)) =
                  ContinuousLinearMap.adjoint Zc (P.grad (R.x k) + P.Jt (R.x k) (R.y k)) := by
                rw [map_add, hz, add_zero]
              rw [heq]
              refine ((ContinuousLinearMap.adjoint Zc).le_opNorm _).trans ?_
              have hadj : ‖ContinuousLinearMap.adjoint Zc‖ = ‖Zc‖ := LinearIsometryEquiv.norm_map _ _
              rw [hadj]
              have : ‖Zc‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
              have := mul_le_mul_of_nonneg_right this (norm_nonneg (P.grad (R.x k) + P.Jt (R.x k) (R.y k)))
              linarith
            have hlagT : Tendsto (fun k => ‖R.d k‖) atTop (nhds 0) →
                Tendsto (lagrangianNorm P R) atTop (nhds 0) ∧ Tendsto (reducedNorm P R B) atTop (nhds 0) := by
              intro hd
              have h1 : Tendsto (lagrangianNorm P R) atTop (nhds 0) := by
                have h2 : Tendsto (fun k => κH * ‖R.d k‖) atTop (nhds 0) := by
                  simpa using hd.const_mul κH
                exact squeeze_zero (fun k => norm_nonneg _) hlag h2
              exact ⟨h1, squeeze_zero (fun k => norm_nonneg _) hred h1⟩
            have hblock : ∀ a b : ℕ → ℝ, Tendsto a atTop (nhds 0) → Tendsto b atTop (nhds 0) →
                Tendsto (fun k => blockNorm (a k) (b k)) atTop (nhds 0) := by
              intro a b ha hb
              unfold blockNorm
              have := ((ha.pow 2).add (hb.pow 2)).sqrt
              simpa using this
            refine ⟨fun hJ => ?_, fun hJ => ⟨L20.1, fun hpos => hlagT (L21 (hPC hpos))⟩⟩
            have hc := L8 hJ
            obtain ⟨hl, hr⟩ := hlagT (L21 hc)
            exact ⟨hCP hc, hblock _ _ hl (L20.2 hJ), hblock _ _ hr (L20.2 hJ)⟩
          have L18 : ∀ k : ℕ, merit P (R.x k) (R.τ k) - merit P (R.x k + R.α k • R.d k) (R.τ k) ≥
              A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
            have key : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E n → F)
                (D : E n → (E n →L[ℝ] F)) (x w : E n) (K : ℝ),
                (∀ t ∈ Set.Icc (0:ℝ) 1, HasFDerivAt φ (D (x + t • w)) (x + t • w)) →
                (∀ t ∈ Set.Icc (0:ℝ) 1, ‖D (x + t • w) w - D x w‖ ≤ K * t * ‖w‖ ^ 2) →
                ‖φ (x + w) - φ x - D x w‖ ≤ K / 2 * ‖w‖ ^ 2 := by
              intro F _ _ φ D x w K hD hb
              set ψ : ℝ → F := fun t => φ (x + t • w) - φ x - t • D x w with hψ
              have hderiv : ∀ t ∈ Set.Icc (0:ℝ) 1,
                  HasDerivAt ψ (D (x + t • w) w - D x w) t := by
                intro t ht
                have h1 : HasDerivAt (fun s : ℝ => x + s • w) w t := by
                  simpa using ((hasDerivAt_id t).smul_const w).const_add x
                have h2 := (hD t ht).comp_hasDerivAt t h1
                have h3 : HasDerivAt (fun s : ℝ => s • D x w) (D x w) t := by
                  simpa using (hasDerivAt_id t).smul_const (D x w)
                exact (h2.sub_const (φ x)).sub h3
              have hcont : ContinuousOn ψ (Set.Icc 0 1) := fun t ht =>
                (hderiv t ht).continuousAt.continuousWithinAt
              have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := ψ) (a := 0) (b := 1)
                (f' := fun t => D (x + t • w) w - D x w) hcont
                (fun t ht => (hderiv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
                (B := fun t => K / 2 * t ^ 2 * ‖w‖ ^ 2) (B' := fun t => K * t * ‖w‖ ^ 2)
                (by simp [hψ])
                (fun t => by
                  have := ((hasDerivAt_pow 2 t).const_mul (K / 2)).mul_const (‖w‖ ^ 2)
                  refine this.congr_deriv ?_
                  simp only [Nat.cast_ofNat, pow_one, Nat.add_one_sub_one]; ring)
                (fun t ht => hb t (Set.Ico_subset_Icc_self ht))
                (show (1:ℝ) ∈ Set.Icc 0 1 by simp)
              simpa [hψ] using this
            obtain ⟨hL, hΓ, hτ₀, hχ₀, hζ₀, hξ₀, hω, hεv, hεv1, hσ, hσ1, hετ, hετ1, hεχ, hεζ, hεζ1,
              hεξ, hεξ1, hη, hη1, hθ⟩ := hA
            obtain ⟨hXo, hXc, -, hfC, hcC, -, -, hgL, -, -, hJL, -⟩ := hP
            obtain ⟨-, hζH, hHk⟩ := hH
            obtain ⟨hg, β, ⟨hβ0, hβ1, hc0, hc1⟩, hβ⟩ := hdet
            have hΔc : ∀ k, 0 ≤ ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖ := by
              intro k
              obtain ⟨-, -, -, -, hcau, -, hJu, hd, -⟩ := hrun k
              have h0 := hcau 0 ⟨le_rfl, hω.le⟩
              rw [hd, map_add, hJu, add_zero]
              simp at h0
              linarith
            have huHu : ∀ k, 0 ≤ ⟪R.u k, R.H k (R.u k)⟫_ℝ := by
              intro k
              obtain ⟨-, -, -, -, -, -, hJu, -⟩ := hrun k
              obtain ⟨-, -, hker⟩ := hHk k
              have hmem : R.u k ∈ LinearMap.ker (P.J (R.x k) : E n →ₗ[ℝ] E m) := by
                rw [LinearMap.mem_ker]; exact hJu
              exact le_trans (mul_nonneg hζH.le (sq_nonneg _)) (hker _ hmem)
            have hτstep : ∀ k, 0 ≤ prev R.τ A.τ₀ k → 0 ≤ R.τ k ∧ R.τ k ≤ prev R.τ A.τ₀ k := by
              intro k hp
              obtain ⟨-, -, -, -, -, -, -, -, hd0, hdn, -⟩ := hrun k
              by_cases hdk : R.d k = 0
              · rw [(hd0 hdk).1]; exact ⟨hp, le_rfl⟩
              · obtain ⟨⟨hτa, hτb⟩, -⟩ := hdn hdk
                by_cases hs : ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ ≤ 0
                · rw [hτa hs]; exact ⟨hp, le_rfl⟩
                · push_neg at hs
                  obtain ⟨hτ1, hτ2⟩ := hτb hs
                  have ht : 0 ≤ (1 - A.σ) * (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) /
                      (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ) :=
                    div_nonneg (mul_nonneg (by linarith) (hΔc k)) hs.le
                  by_cases hpt : prev R.τ A.τ₀ k ≤ (1 - A.σ) *
                      (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) /
                      (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ)
                  · rw [hτ1 hpt]; exact ⟨hp, le_rfl⟩
                  · push_neg at hpt
                    rw [hτ2 hpt]
                    exact ⟨le_min (mul_nonneg (by linarith) hp) ht, (min_le_right _ _).trans hpt.le⟩
            have hτb : ∀ k, 0 ≤ R.τ k ∧ R.τ k ≤ A.τ₀ := by
              intro k
              induction k with
              | zero => exact hτstep 0 hτ₀.le
              | succ k ih =>
                have := hτstep (k + 1) ih.1
                exact ⟨this.1, this.2.trans ih.2⟩
            have hΔl : ∀ k, 0 ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              intro k
              obtain ⟨-, -, -, -, -, -, -, -, hd0, hdn, -⟩ := hrun k
              have hc := hΔc k
              have hu := huHu k
              have ht0 := (hτb k).1
              unfold deltaL
              by_cases hdk : R.d k = 0
              · simp [hdk]
              obtain ⟨⟨-, hτb'⟩, -⟩ := hdn hdk
              by_cases hs : ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ ≤ 0
              · have h1 : 0 ≤ -⟪R.g k, R.d k⟫_ℝ := by linarith
                have h2 := mul_nonneg ht0 h1
                linarith
              · push_neg at hs
                obtain ⟨hτ1, hτ2⟩ := hτb' hs
                have hle : R.τ k ≤ (1 - A.σ) *
                      (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) /
                      (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ) := by
                  by_cases hpt : prev R.τ A.τ₀ k ≤ (1 - A.σ) *
                      (‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖) /
                      (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ)
                  · rw [hτ1 hpt]; exact hpt
                  · push_neg at hpt
                    rw [hτ2 hpt]; exact min_le_right _ _
                have := (le_div_iff₀ hs).1 hle
                linarith [mul_nonneg ht0 hu, mul_nonneg hσ.le hc]
            have hξstep : ∀ k, 0 ≤ prev R.ξ A.ξ₀ k → 0 ≤ R.ξ k ∧ R.ξ k ≤ prev R.ξ A.ξ₀ k ∧
                (R.d k ≠ 0 → R.ξ k ≤ xiTrial P R k) := by
              intro k hp
              obtain ⟨-, -, -, -, -, -, -, -, hd0, hdn, -⟩ := hrun k
              have htr : 0 ≤ xiTrial P R k := by
                unfold xiTrial
                split_ifs
                · exact div_nonneg (hΔl k) (mul_nonneg (hτb k).1 (sq_nonneg _))
                · exact div_nonneg (hΔl k) (sq_nonneg _)
              by_cases hdk : R.d k = 0
              · rw [(hd0 hdk).2.2.2.1]; exact ⟨hp, le_rfl, fun h => absurd hdk h⟩
              · obtain ⟨-, -, ⟨hξ1, hξ2⟩, -⟩ := hdn hdk
                by_cases hpt : prev R.ξ A.ξ₀ k ≤ xiTrial P R k
                · rw [hξ1 hpt]; exact ⟨hp, le_rfl, fun _ => hpt⟩
                · push_neg at hpt
                  rw [hξ2 hpt]
                  exact ⟨le_min (mul_nonneg (by linarith) hp) htr, (min_le_right _ _).trans hpt.le,
                    fun _ => min_le_right _ _⟩
            have hξb : ∀ k, 0 ≤ R.ξ k ∧ R.ξ k ≤ A.ξ₀ := by
              intro k
              induction k with
              | zero => exact ⟨(hξstep 0 hξ₀.le).1, (hξstep 0 hξ₀.le).2.1⟩
              | succ k ih =>
                have := hξstep (k + 1) ih.1
                exact ⟨this.1, this.2.1.trans ih.2⟩
            have hprevξ : ∀ k, 0 ≤ prev R.ξ A.ξ₀ k := by
              intro k
              cases k with
              | zero => exact hξ₀.le
              | succ k => exact (hξb k).1
            have hfd : ∀ y ∈ X, DifferentiableAt ℝ P.f y := fun y hy =>
              (hfC.differentiableOn one_ne_zero).differentiableAt (hXo.mem_nhds hy)
            have hcd : ∀ y ∈ X, DifferentiableAt ℝ P.c y := fun y hy =>
              (hcC.differentiableOn one_ne_zero).differentiableAt (hXo.mem_nhds hy)
            -- main
            intro k
            obtain ⟨-, -, -, -, -, -, -, -, hd0, hdn, hxk⟩ := hrun k
            by_cases hdk : R.d k = 0
            · simp [hdk, deltaL]
            obtain ⟨-, -, hξr, hαr⟩ := hdn hdk
            have hτ := hτb k
            have hξ := hξb k
            have hξt : R.ξ k ≤ xiTrial P R k := (hξstep k (hprevξ k)).2.2 hdk
            have hΔ := hΔl k
            have hd2 : 0 < ‖R.d k‖ ^ 2 := pow_pos (norm_pos_iff.2 hdk) 2
            have hden : 0 < R.τ k * A.L + A.Γ := add_pos_of_nonneg_of_pos (mul_nonneg hτ.1 hL.le) hΓ
            have hD : 0 < (R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2 := mul_pos hden hd2
            have hc2 : 0 ≤ 2 * (1 - A.η) * β := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hβ0.le
            have hβΔ : 2 * (1 - A.η) * β * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) ≤
                2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hη1.le) hΔ) (sub_nonneg.2 hβ1)]
            have hlo0 : 0 ≤ projLo A R k := by
              unfold projLo; rw [hβ k]
              split_ifs
              · exact div_nonneg (mul_nonneg (mul_nonneg hc2 hξ.1) hτ.1) hden.le
              · exact div_nonneg (mul_nonneg hc2 hξ.1) hden.le
            have hcnn : 0 ≤ 2 * (1 - A.η) * β * A.ξ₀ * max A.τ₀ 1 :=
              mul_nonneg (mul_nonneg hc2 hξ₀.le) (le_max_of_le_right zero_le_one)
            have hlo1 : projLo A R k ≤ 1 := by
              unfold projLo; rw [hβ k]
              have hΓle : A.Γ ≤ R.τ k * A.L + A.Γ := by linarith [mul_nonneg hτ.1 hL.le]
              split_ifs
              · refine le_trans (div_le_div₀ hcnn ?_ hΓ hΓle) hc1
                exact mul_le_mul (mul_le_mul_of_nonneg_left hξ.2 hc2) (hτ.2.trans (le_max_left _ _))
                  hτ.1 (mul_nonneg hc2 hξ₀.le)
              · refine le_trans (div_le_div₀ hcnn ?_ hΓ hΓle) hc1
                have := mul_le_mul (mul_le_mul_of_nonneg_left hξ.2 hc2) (le_max_right A.τ₀ 1)
                  zero_le_one (mul_nonneg hc2 hξ₀.le)
                linarith
            have hloD : projLo A R k * ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) ≤
                2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              unfold projLo xiTrial at *
              rw [hβ k]
              split_ifs at hξt ⊢ with hT
              · have e : 2 * (1 - A.η) * β * R.ξ k * R.τ k / (R.τ k * A.L + A.Γ) *
                    ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) =
                    2 * (1 - A.η) * β * (R.ξ k * (R.τ k * ‖R.d k‖ ^ 2)) := by
                  field_simp
                have hX : R.ξ k * (R.τ k * ‖R.d k‖ ^ 2) ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
                  rcases hτ.1.eq_or_lt with h | h
                  · have h0 : R.ξ k * (R.τ k * ‖R.d k‖ ^ 2) = 0 := by rw [← h]; ring
                    linarith
                  · exact (le_div_iff₀ (mul_pos h hd2)).1 hξt
                rw [e]
                exact le_trans (mul_le_mul_of_nonneg_left hX hc2) hβΔ
              · have e : 2 * (1 - A.η) * β * R.ξ k / (R.τ k * A.L + A.Γ) *
                    ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) =
                    2 * (1 - A.η) * β * (R.ξ k * ‖R.d k‖ ^ 2) := by
                  field_simp
                have hX : R.ξ k * ‖R.d k‖ ^ 2 ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) :=
                  (le_div_iff₀ hd2).1 hξt
                rw [e]
                exact le_trans (mul_le_mul_of_nonneg_left hX hc2) hβΔ
            have haS1 : alphaSuff P A R k ≤ 1 := min_le_right _ _
            have haSD : alphaSuff P A R k * ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) ≤
                2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              have h1 : alphaSuff P A R k ≤ 2 * (1 - A.η) * β * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) /
                  ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) := by
                unfold alphaSuff; rw [hβ k]; exact min_le_left _ _
              have h2 := mul_le_mul_of_nonneg_right h1 hD.le
              rw [div_mul_cancel₀ _ hD.ne'] at h2
              exact h2.trans hβΔ
            have hαeq : R.α k = max (projLo A R k) (min (alphaSuff P A R k) (projHi A R k)) := hαr
            have hα0 : 0 ≤ R.α k := by rw [hαeq]; exact le_trans hlo0 (le_max_left _ _)
            have hαle : R.α k ≤ max (projLo A R k) (alphaSuff P A R k) := by
              rw [hαeq]; exact max_le_max le_rfl (min_le_left _ _)
            have hα1 : R.α k ≤ 1 := hαle.trans (max_le hlo1 haS1)
            have hαD : R.α k * ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) ≤
                2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              refine le_trans (mul_le_mul_of_nonneg_right hαle hD.le) ?_
              rw [max_mul_of_nonneg _ _ hD.le]
              exact max_le hloD haSD
            -- analytic part
            set x := R.x k with hxdef
            set d := R.d k with hddef
            set α := R.α k with hαdef
            have hxX : x ∈ X := hx k
            have hx'X : x + α • d ∈ X := hxk ▸ hx (k + 1)
            have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • (α • d) ∈ X := fun t ht =>
              hXc.add_smul_mem hxX hx'X ht
            have hw : ‖α • d‖ ^ 2 = α ^ 2 * ‖d‖ ^ 2 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα0]; ring
            have hF := key ℝ P.f (fun y => InnerProductSpace.toDual ℝ (E n) (P.grad y)) x (α • d) A.L
              (fun t ht => hasGradientAt_iff_hasFDerivAt.1 ((hfd _ (hseg t ht)).hasGradientAt))
              (fun t ht => by
                simp only [InnerProductSpace.toDual_apply_apply]
                rw [← inner_sub_left, Real.norm_eq_abs]
                refine le_trans (abs_real_inner_le_norm _ _) ?_
                have := hgL _ (hseg t ht) _ hxX
                rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
                exact le_trans (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (le_of_eq (by ring)))
            have hC := key (E m) P.c P.J x (α • d) A.Γ
              (fun t ht => (hcd _ (hseg t ht)).hasFDerivAt)
              (fun t ht => by
                rw [← ContinuousLinearMap.sub_apply]
                refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
                have := hJL _ (hseg t ht) _ hxX
                rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at this
                exact le_trans (mul_le_mul_of_nonneg_right this (norm_nonneg _)) (le_of_eq (by ring)))
            simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_right, hw] at hF
            rw [hw] at hC
            have hF' : P.f (x + α • d) ≤ P.f x + α * ⟪R.g k, d⟫_ℝ + A.L / 2 * (α ^ 2 * ‖d‖ ^ 2) := by
              rw [hg k]
              have := le_abs_self (P.f (x + α • d) - P.f x - α * ⟪P.grad x, d⟫_ℝ)
              rw [Real.norm_eq_abs] at hF
              linarith
            have hC' : ‖P.c (x + α • d)‖ ≤ ‖P.c x + P.J x (α • d)‖ + A.Γ / 2 * (α ^ 2 * ‖d‖ ^ 2) := by
              have := norm_add_le (P.c x + P.J x (α • d)) (P.c (x + α • d) - P.c x - P.J x (α • d))
              have e : P.c x + P.J x (α • d) + (P.c (x + α • d) - P.c x - P.J x (α • d)) =
                P.c (x + α • d) := by abel
              rw [e] at this
              linarith
            have hconv : ‖P.c x + P.J x (α • d)‖ ≤ (1 - α) * ‖P.c x‖ + α * ‖P.c x + P.J x d‖ := by
              have e : P.c x + P.J x (α • d) = (1 - α) • P.c x + α • (P.c x + P.J x d) := by
                rw [map_smul, smul_add, sub_smul, one_smul]; abel
              rw [e]
              refine le_trans (norm_add_le _ _) ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα0,
                abs_of_nonneg (by linarith)]
            have hτF := mul_le_mul_of_nonneg_left hF' hτ.1
            have hαA := mul_le_mul_of_nonneg_left hαD hα0
            unfold merit
            unfold deltaL at hαA ⊢
            linear_combination hτF + hC' + hconv + (1/2 : ℝ) * hαA
          have L8 : EventualFullRank P R → ConstantMerit R := by
            intro hJ
            obtain ⟨κg, hκgdef⟩ : ∃ κg : ℝ, κg = 1 := ⟨1, rfl⟩
            have hκg : 0 < κg := by rw [hκgdef]; exact one_pos
            have hg : ∀ k, ‖R.g k - P.grad (R.x k)‖ ≤ κg := by
              intro k; rw [hdet.1 k, sub_self, norm_zero, hκgdef]; exact zero_le_one
            clear hκgdef
            set_option maxHeartbeats 2000000 in
            classical
            rcases hA with ⟨hL, hΓ, hτ0, hχ0, hζ0, hξ0, hω, hεv, hεv1,
              hσ, hσ1, hετ, hετ1, hrest⟩
            rcases hP with ⟨hopen, hconv, hmn, hdf, hdc, hfup, hflo, hglip,
              hgb, hcb, hJlip, hJb⟩
            rcases hH with ⟨hκH, hζH, hHs⟩
            obtain ⟨G₀, hG₀, hbG⟩ := hgb.exists_pos_norm_le
            obtain ⟨C, hC, hbC⟩ := hcb.exists_pos_norm_le
            obtain ⟨B, hB, hbB⟩ := hJb.exists_pos_norm_le
            let G := κg + G₀
            have hG : 0 < G := by dsimp [G]; positivity
            have hgB (k : ℕ) : ‖R.g k‖ ≤ G := by
              have h := norm_add_le (R.g k - P.grad (R.x k)) (P.grad (R.x k))
              rw [sub_add_cancel] at h
              exact h.trans (add_le_add (hg k) (hbG _ ⟨R.x k, hx k, rfl⟩))
            have hcB (k : ℕ) : ‖P.c (R.x k)‖ ≤ C := hbC _ ⟨R.x k, hx k, rfl⟩
            have hJB (k : ℕ) : ‖P.J (R.x k)‖ ≤ B := hbB _ ⟨R.x k, hx k, rfl⟩
            have hJtB (k : ℕ) (z : E m) : ‖P.Jt (R.x k) z‖ ≤ B * ‖z‖ := by
              have h := (P.Jt (R.x k)).le_opNorm z
              have heq : ‖P.Jt (R.x k)‖ = ‖P.J (R.x k)‖ :=
                ContinuousLinearMap.adjoint.norm_map _
              rw [heq] at h
              exact h.trans (mul_le_mul_of_nonneg_right (hJB k) (norm_nonneg _))
            have hJu (k : ℕ) : P.J (R.x k) (R.u k) = 0 := (hrun k).2.2.2.2.2.2.1
            have hd (k : ℕ) : R.d k = R.v k + R.u k := (hrun k).2.2.2.2.2.2.2.1
            have hvB (k : ℕ) : ‖R.v k‖ ≤ A.ω * (B * C) := by
              exact (hrun k).2.2.2.1 |>.trans
                (mul_le_mul_of_nonneg_left ((hJtB k _).trans
                  (mul_le_mul_of_nonneg_left (hcB k) hB.le)) hω.le)
            have hstat (k : ℕ) :
                ⟪R.u k, R.H k (R.u k)⟫_ℝ =
                  -⟪R.g k, R.u k⟫_ℝ - ⟪R.u k, R.H k (R.v k)⟫_ℝ := by
              have hz : ⟪R.u k, P.Jt (R.x k) (R.y k)⟫_ℝ = 0 := by
                change ⟪R.u k, ContinuousLinearMap.adjoint (P.J (R.x k)) (R.y k)⟫_ℝ = 0
                rw [ContinuousLinearMap.adjoint_inner_right, hJu k, inner_zero_left]
              have he := congrArg (fun w => ⟪R.u k, w⟫_ℝ) ((hrun k).2.2.2.2.2.1)
              simp only [inner_add_right, inner_neg_right, hz] at he
              have hc := real_inner_comm (R.u k) (R.g k)
              linarith only [he, hc]
            let U := (G + κH * (A.ω * (B * C))) / ζH
            have hU : 0 < U := by dsimp [U]; positivity
            have huB (k : ℕ) : ‖R.u k‖ ≤ U := by
              have hco := (hHs k).2.2 (R.u k) (by change P.J (R.x k) (R.u k) = 0; exact hJu k)
              have hgu := real_inner_le_norm (-(R.g k)) (R.u k)
              have huv := real_inner_le_norm (R.u k) (-(R.H k (R.v k)))
              simp only [inner_neg_left, inner_neg_right, norm_neg] at hgu huv
              have hHv : ‖R.H k (R.v k)‖ ≤ κH * (A.ω * (B * C)) :=
                ((R.H k).le_opNorm _).trans
                  (mul_le_mul (hHs k).2.1 (hvB k) (norm_nonneg _) hκH.le)
              have h1 := mul_le_mul_of_nonneg_right (hgB k) (norm_nonneg (R.u k))
              have h2 := mul_le_mul_of_nonneg_left hHv (norm_nonneg (R.u k))
              rw [hstat k] at hco
              have hh : ζH * ‖R.u k‖ ^ 2 ≤
                  (G + κH * (A.ω * (B * C))) * ‖R.u k‖ := by nlinarith only [hco, hgu, huv, h1, h2]
              by_cases hz : ‖R.u k‖ = 0
              · rw [hz]; exact hU.le
              · have hp : 0 < ‖R.u k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
                apply (le_div_iff₀ hζH).2
                nlinarith only [hh, hp]
            let D := A.ω * (G + κH * U)
            have hD : 0 < D := by dsimp [D]; positivity
            let den := fun k => ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ
            have hden (k : ℕ) : den k ≤ D * ‖P.Jt (R.x k) (P.c (R.x k))‖ := by
              have he : den k = ⟪R.g k, R.v k⟫_ℝ - ⟪R.u k, R.H k (R.v k)⟫_ℝ := by
                dsimp [den]
                rw [hd k, inner_add_right, hstat k]
                ring
              have h1 := real_inner_le_norm (R.g k) (R.v k)
              have h2 := real_inner_le_norm (-(R.u k)) (R.H k (R.v k))
              simp only [inner_neg_left, norm_neg] at h2
              have h3 : ‖R.H k (R.v k)‖ ≤ κH * ‖R.v k‖ :=
                ((R.H k).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_right (hHs k).2.1 (norm_nonneg _))
              have h4 := mul_le_mul_of_nonneg_right (hgB k) (norm_nonneg (R.v k))
              have h5 := mul_le_mul (huB k) h3 (norm_nonneg _) hU.le
              have h6 := mul_le_mul_of_nonneg_left ((hrun k).2.2.2.1)
                (show 0 ≤ G + κH * U by positivity)
              rw [he]
              dsimp [D]
              nlinarith only [h1, h2, h4, h5, h6]
            let a := min A.ω (1 / (B ^ 2 + 1))
            have ha : 0 < a := by dsimp [a]; positivity
            have haω : a ≤ A.ω := min_le_left _ _
            have haB : a * B ^ 2 ≤ 1 := by
              have h := min_le_right A.ω (1 / (B ^ 2 + 1))
              have hh : 0 < B ^ 2 + 1 := by positivity
              have hh' : a * (B ^ 2 + 1) ≤ 1 := (le_div_iff₀ hh).1 h
              nlinarith only [hh', ha]
            let rad := fun k => ‖P.c (R.x k) + a • P.J (R.x k) (-(P.Jt (R.x k) (P.c (R.x k))))‖
            have hrad (k : ℕ) :
                (rad k) ^ 2 ≤ ‖P.c (R.x k)‖ ^ 2 - a * ‖P.Jt (R.x k) (P.c (R.x k))‖ ^ 2 := by
              have hi : ⟪P.c (R.x k), P.J (R.x k) (-(P.Jt (R.x k) (P.c (R.x k))))⟫_ℝ =
                  -‖P.Jt (R.x k) (P.c (R.x k))‖ ^ 2 := by
                rw [map_neg, inner_neg_right]
                congr 1
                rw [← ContinuousLinearMap.adjoint_inner_left]
                change ⟪P.Jt (R.x k) (P.c (R.x k)), P.Jt (R.x k) (P.c (R.x k))⟫_ℝ = _
                exact real_inner_self_eq_norm_sq _
              have hz : ‖P.J (R.x k) (-(P.Jt (R.x k) (P.c (R.x k))))‖ ≤
                  B * ‖P.Jt (R.x k) (P.c (R.x k))‖ := by
                simpa only [norm_neg] using ((P.J (R.x k)).le_opNorm (-(P.Jt (R.x k) (P.c (R.x k))))).trans
                  (mul_le_mul_of_nonneg_right (hJB k) (norm_nonneg _))
              have hz2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hz
              have hm := mul_le_mul_of_nonneg_left hz2 (sq_nonneg a)
              have hm' := mul_le_mul_of_nonneg_right haB
                (show 0 ≤ a * ‖P.Jt (R.x k) (P.c (R.x k))‖ ^ 2 by positivity)
              dsimp [rad]
              rw [norm_add_sq_real, inner_smul_right, hi, norm_smul,
                Real.norm_eq_abs, abs_of_pos ha]
              nlinarith only [hm, hm']
            have hradle (k : ℕ) : rad k ≤ ‖P.c (R.x k)‖ := by
              have h := hrad k
              have hp : 0 ≤ a * ‖P.Jt (R.x k) (P.c (R.x k))‖ ^ 2 := by positivity
              have hn := norm_nonneg (P.c (R.x k))
              have hr : 0 ≤ rad k := norm_nonneg _
              nlinarith only [h, hp, hn, hr]
            let red := fun k => ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖
            have hred (k : ℕ) : A.εv * (‖P.c (R.x k)‖ - rad k) ≤ red k := by
              have h := (hrun k).2.2.2.2.1 a ⟨ha.le, haω⟩
              dsimp [red]
              rw [hd k, map_add, hJu k, add_zero]
              exact h
            have hredpos (k : ℕ) (hk : 0 < den k) : 0 < red k := by
              have hw : 0 < ‖P.Jt (R.x k) (P.c (R.x k))‖ := by
                have h := hden k
                nlinarith only [h, hk, hD]
              have hsq : 0 < a * ‖P.Jt (R.x k) (P.c (R.x k))‖ ^ 2 := by positivity
              have hh := hrad k
              have hn := norm_nonneg (P.c (R.x k))
              have hr : 0 ≤ rad k := norm_nonneg _
              have hlt : rad k < ‖P.c (R.x k)‖ := by nlinarith only [hh, hsq, hn, hr]
              exact lt_of_lt_of_le (mul_pos hεv (sub_pos.mpr hlt)) (hred k)
            obtain ⟨kJ, s, hs, hRank⟩ := hJ
            let F := A.εv * (a * s ^ 2 / 2)
            have hF : 0 < F := by dsimp [F]; positivity
            have hredB (k : ℕ) (hk : kJ ≤ k) : F * ‖P.c (R.x k)‖ ≤ red k := by
              have hw := hRank k hk (P.c (R.x k))
              have hw2 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hw
              have hh := mul_le_mul_of_nonneg_left hw2 ha.le
              have hr := hrad k
              have hrl := hradle k
              have hrl0 : 0 ≤ rad k := norm_nonneg _
              have hc0 := norm_nonneg (P.c (R.x k))
              have hbasic : a * s ^ 2 * ‖P.c (R.x k)‖ ^ 2 ≤
                  2 * ‖P.c (R.x k)‖ * (‖P.c (R.x k)‖ - rad k) := by
                nlinarith only [hh, hr, sq_nonneg (‖P.c (R.x k)‖ - rad k)]
              have hlin : (a * s ^ 2 / 2) * ‖P.c (R.x k)‖ ≤ ‖P.c (R.x k)‖ - rad k := by
                by_cases hc : ‖P.c (R.x k)‖ = 0
                · simpa only [hc, mul_zero] using sub_nonneg.mpr hrl
                · have hcpos : 0 < ‖P.c (R.x k)‖ := lt_of_le_of_ne hc0 (Ne.symm hc)
                  nlinarith only [hbasic, hcpos]
              exact (by dsimp [F]; nlinarith only [mul_le_mul_of_nonneg_left hlin hεv.le] :
                F * ‖P.c (R.x k)‖ ≤ A.εv * (‖P.c (R.x k)‖ - rad k)) |>.trans (hred k)
            let T := (1 - A.σ) * F / (D * B)
            have hT : 0 < T := by dsimp [T]; positivity
            let trial := fun k => (1 - A.σ) * red k / den k
            have htrial (k : ℕ) (hk : 0 < den k) : 0 < trial k := by
              dsimp [trial]
              exact div_pos (mul_pos (sub_pos.mpr hσ1) (hredpos k hk)) hk
            have htrialB (k : ℕ) (hk : kJ ≤ k) (hp : 0 < den k) : T ≤ trial k := by
              have hdc : den k ≤ D * (B * ‖P.c (R.x k)‖) :=
                (hden k).trans (mul_le_mul_of_nonneg_left (hJtB k _) hD.le)
              apply (le_div_iff₀ hp).2
              calc
                T * den k ≤ T * (D * (B * ‖P.c (R.x k)‖)) :=
                  mul_le_mul_of_nonneg_left hdc hT.le
                _ = (1 - A.σ) * (F * ‖P.c (R.x k)‖) := by
                  dsimp [T]
                  field_simp [ne_of_gt hD, ne_of_gt hB]
                _ ≤ (1 - A.σ) * red k :=
                  mul_le_mul_of_nonneg_left (hredB k hk) (sub_nonneg.mpr hσ1.le)
            let q := 1 - A.ετ
            have hq : 0 < q := sub_pos.mpr hετ1
            have hq1 : q < 1 := by dsimp [q]; linarith
            have hupdate (k : ℕ) : R.τ k = prev R.τ A.τ₀ k ∨
                (R.τ k = min (q * prev R.τ A.τ₀ k) (trial k) ∧
                  0 < trial k ∧ trial k < prev R.τ A.τ₀ k ∧
                  (kJ ≤ k → T ≤ trial k)) := by
              by_cases hd0 : R.d k = 0
              · exact Or.inl (((hrun k).2.2.2.2.2.2.2.2.1 hd0).1)
              · have ht := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).1
                by_cases hp : 0 < den k
                · have hrule := ht.2 hp
                  change (prev R.τ A.τ₀ k ≤ trial k → R.τ k = prev R.τ A.τ₀ k) ∧
                    (trial k < prev R.τ A.τ₀ k → R.τ k = min (q * prev R.τ A.τ₀ k) (trial k)) at hrule
                  by_cases he : prev R.τ A.τ₀ k ≤ trial k
                  · exact Or.inl (hrule.1 he)
                  · exact Or.inr ⟨hrule.2 (lt_of_not_ge he), htrial k hp,
                      lt_of_not_ge he, fun hk => htrialB k hk hp⟩
                · exact Or.inl (ht.1 (le_of_not_gt hp))
            have hτpos : ∀ k, 0 < R.τ k := by
              intro k
              induction k with
              | zero =>
                rcases hupdate 0 with he | ⟨he, ht, hlt, hb⟩
                · rw [he]; exact hτ0
                · rw [he]
                  exact lt_min (mul_pos hq hτ0) ht
              | succ k ih =>
                rcases hupdate (k + 1) with he | ⟨he, ht, hlt, hb⟩
                · rw [he]; exact ih
                · rw [he]
                  exact lt_min (mul_pos hq ih) ht
            let l := min (R.τ kJ) (q * T)
            have hl : 0 < l := lt_min (hτpos kJ) (mul_pos hq hT)
            have hlower : ∀ i : ℕ, l ≤ R.τ (kJ + i) := by
              intro i
              induction i with
              | zero => simpa only [Nat.add_zero] using (min_le_left (R.τ kJ) (q * T))
              | succ i ih =>
                rcases hupdate (kJ + i + 1) with he | ⟨he, ht, hlt, hb⟩
                · rw [Nat.add_succ, he]; exact ih
                · have htB := hb (by omega)
                  have hp : T ≤ prev R.τ A.τ₀ (kJ + i + 1) := htB.trans hlt.le
                  have hqT : q * T ≤ T := by nlinarith only [hq1, hT]
                  have hlow : q * T ≤ R.τ (kJ + i + 1) := by
                    rw [he]
                    exact le_min (mul_le_mul_of_nonneg_left hp hq.le) (hqT.trans htB)
                  exact (min_le_right (R.τ kJ) (q * T)).trans (by simpa only [Nat.add_succ] using hlow)
            let S : Set ℝ := Set.range (fun i : ℕ => R.τ (kJ + i))
            have hSne : S.Nonempty := ⟨R.τ (kJ + 0), ⟨0, rfl⟩⟩
            have hSlower : ∀ z ∈ S, l ≤ z := by
              rintro z ⟨i, rfl⟩
              exact hlower i
            have hSb : BddBelow S := ⟨l, hSlower⟩
            let b := sInf S
            have hb : 0 < b := hl.trans_le (le_csInf hSne hSlower)
            have hbq : b < b / q := by
              apply (lt_div_iff₀ hq).2
              nlinarith only [hq1, hb]
            obtain ⟨z, ⟨i, rfl⟩, hi⟩ := exists_lt_of_csInf_lt hSne hbq
            let K := kJ + i
            have hK : q * R.τ K < b := by
              have hh := (lt_div_iff₀ hq).1 hi
              dsimp [K]
              nlinarith only [hh]
            have hconst : ∀ j : ℕ, R.τ (K + j) = R.τ K := by
              intro j
              induction j with
              | zero => simp
              | succ j ih =>
                rcases hupdate (K + j + 1) with he | ⟨he, ht, hlt, hbound⟩
                · simpa only [prev, ih, Nat.add_succ] using he
                · have hprev : prev R.τ A.τ₀ (K + j + 1) = R.τ K := by simpa only [prev] using ih
                  have hltb : R.τ (K + j + 1) < b :=
                    lt_of_le_of_lt (by rw [he, hprev]; exact min_le_left _ _) hK
                  have hmem : R.τ (K + j + 1) ∈ S := by
                    refine ⟨i + j + 1, ?_⟩
                    dsimp [K]
                    congr 1 <;> omega
                  exact False.elim (not_lt_of_ge (csInf_le hSb hmem) hltb)
            refine ⟨K, R.τ K, hτpos K, ?_⟩
            intro k hk
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
            exact hconst j
          have L20 : Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) ∧
              (EventualFullRank P R → Tendsto (fun k => ‖P.c (R.x k)‖) atTop (nhds 0)) := by
            classical
            rcases hA with ⟨hL, hΓ, hτ₀, hχ₀, hζ₀, hξ₀, hω, hεv, hεv1, hσ, hσ1,
              hετ, hετ1, hεχ, hεζ, hεζ1, hεξ, hεξ1, hη, hη1, hθ⟩
            rcases hP with ⟨hX, hconv, hmn, hfd, hcd, hfup, hflow, hglip, hgb, hcb, hJlip, hJb⟩
            rcases hdet with ⟨hgrad, β, hβcond, hβ⟩
            have hβpos : 0 < β := hβcond.1
            rcases hH with ⟨hκH, hζH, hH⟩
            obtain ⟨G, hG, hGbound⟩ := hgb.exists_pos_norm_le
            obtain ⟨C, hC, hCbound⟩ := hcb.exists_pos_norm_le
            obtain ⟨J, hJ, hJbound⟩ := hJb.exists_pos_norm_le
            have hg : ∀ k, ‖R.g k‖ ≤ G := fun k => by
              rw [hgrad]; exact hGbound _ ⟨R.x k, hx k, rfl⟩
            have hc : ∀ k, ‖P.c (R.x k)‖ ≤ C := fun k => hCbound _ ⟨R.x k, hx k, rfl⟩
            have hJk : ∀ k, ‖P.J (R.x k)‖ ≤ J := fun k => hJbound _ ⟨R.x k, hx k, rfl⟩
            have hJu : ∀ k, P.J (R.x k) (R.u k) = 0 := fun k => (hrun k).2.2.2.2.2.2.1
            have hd : ∀ k, R.d k = R.v k + R.u k := fun k => (hrun k).2.2.2.2.2.2.2.1
            have hvbound : ∀ k, ‖R.v k‖ ≤ A.ω * ‖P.Jt (R.x k) (P.c (R.x k))‖ :=
              fun k => (hrun k).2.2.2.1
            have horth : ∀ k, ⟪R.v k, R.u k⟫_ℝ = 0 := by
              intro k
              obtain ⟨z, hz⟩ := (hrun k).2.2.1
              rw [← hz]
              change ⟪(ContinuousLinearMap.adjoint (P.J (R.x k))) z, R.u k⟫_ℝ = 0
              rw [ContinuousLinearMap.adjoint_inner_left, hJu, inner_zero_right]
            have hdsq : ∀ k, ‖R.d k‖ ^ 2 = ‖R.v k‖ ^ 2 + ‖R.u k‖ ^ 2 := by
              intro k
              rw [hd, norm_add_sq_real, horth]
              ring
            have hucoerc : ∀ k, ζH * ‖R.u k‖ ^ 2 ≤ ⟪R.u k, R.H k (R.u k)⟫_ℝ :=
              fun k => (hH k).2.2 _ (hJu k)
            have hstation : ∀ k, ⟪R.u k, R.H k (R.u k)⟫_ℝ =
                -⟪R.u k, R.g k⟫_ℝ - ⟪R.u k, R.H k (R.v k)⟫_ℝ := by
              intro k
              have h := congrArg (fun z => ⟪R.u k, z⟫_ℝ) (hrun k).2.2.2.2.2.1
              simp only [inner_add_right, inner_neg_right, Problem.Jt,
                ContinuousLinearMap.adjoint_inner_right, hJu, inner_zero_left] at h
              linarith
            have hqbound : ∀ k, ‖P.Jt (R.x k) (P.c (R.x k))‖ ≤ J * C := by
              intro k
              calc
                _ ≤ ‖P.Jt (R.x k)‖ * ‖P.c (R.x k)‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ J * C := by
                  rw [Problem.Jt, ContinuousLinearMap.adjoint.norm_map]
                  exact mul_le_mul (hJk k) (hc k) (norm_nonneg _) hJ.le
            have hv : ∀ k, ‖R.v k‖ ≤ A.ω * (J * C) := by
              intro k
              exact (hvbound k).trans (mul_le_mul_of_nonneg_left (hqbound k) hω.le)
            have hu : ∀ k, ‖R.u k‖ ≤ (G + κH * (A.ω * (J * C))) / ζH := by
              intro k
              have h1 := norm_inner_le_norm (𝕜 := ℝ) (R.u k) (R.g k)
              have h2 := norm_inner_le_norm (𝕜 := ℝ) (R.u k) (R.H k (R.v k))
              have h3 := (R.H k).le_opNorm (R.v k)
              have h4 : ‖R.H k (R.v k)‖ ≤ κH * (A.ω * (J * C)) :=
                h3.trans (mul_le_mul (hH k).2.1 (hv k) (norm_nonneg _) hκH.le)
              rw [Real.norm_eq_abs] at h1 h2
              have h5 := (neg_le_abs ⟪R.u k, R.g k⟫_ℝ).trans (h1.trans (mul_le_mul_of_nonneg_left (hg k) (norm_nonneg _)))
              have h6 := (neg_le_abs ⟪R.u k, R.H k (R.v k)⟫_ℝ).trans
                (h2.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
              have h7 := hucoerc k
              rw [hstation] at h7
              apply (le_div_iff₀ hζH).2
              by_cases hz : ‖R.u k‖ = 0
              · simpa [hz] using (show 0 ≤ G + κH * (A.ω * (J * C)) by positivity)
              · have hn : 0 < ‖R.u k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
                apply le_of_mul_le_mul_left (a := ‖R.u k‖) _ hn
                linarith only [h5, h6, h7]
            let q : ℕ → ℝ := fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖
            let red : ℕ → ℝ := fun k => ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.v k)‖
            let a : ℝ := min A.ω (1 / J ^ 2)
            have ha : 0 < a := lt_min hω (by positivity)
            have haω : a ≤ A.ω := min_le_left _ _
            have haJ : a * J ^ 2 ≤ 1 := by
              have := min_le_right A.ω (1 / J ^ 2)
              exact (le_div_iff₀ (sq_pos_of_pos hJ)).mp this
            have hred : ∀ k, A.εv * a / (2 * C) * q k ^ 2 ≤ red k := by
              intro k
              let c := P.c (R.x k)
              let w := P.Jt (R.x k) c
              let z := P.J (R.x k) (-w)
              have hw : ‖w‖ = q k := rfl
              have hz : ‖z‖ ≤ J * q k := by
                calc
                  ‖z‖ ≤ ‖P.J (R.x k)‖ * ‖-w‖ := ContinuousLinearMap.le_opNorm _ _
                  _ ≤ J * q k := by rw [norm_neg, hw]; gcongr; exact hJk k
              have hi : ⟪c, z⟫_ℝ = -(q k ^ 2) := by
                dsimp [z]
                rw [map_neg, inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left]
                change -⟪w, w⟫_ℝ = -(q k ^ 2)
                rw [real_inner_self_eq_norm_sq, hw]
              have hzsq : ‖z‖ ^ 2 ≤ J ^ 2 * q k ^ 2 := by
                exact (sq_le_sq₀ (norm_nonneg z) (mul_nonneg hJ.le (norm_nonneg _))).2 hz |>.trans_eq (by ring)
              have hb : ‖c + a • z‖ ^ 2 ≤ ‖c‖ ^ 2 - a * q k ^ 2 := by
                rw [norm_add_sq_real, inner_smul_right, hi, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
                have h1 := mul_le_mul_of_nonneg_left hzsq (sq_nonneg a)
                have h2 := mul_le_mul_of_nonneg_right haJ (show 0 ≤ a * q k ^ 2 by positivity)
                linarith only [h1, h2]
              have hbn : ‖c + a • z‖ ≤ ‖c‖ := by
                nlinarith only [hb, norm_nonneg c, norm_nonneg (c + a • z), mul_nonneg ha.le (sq_nonneg (q k))]
              have hr : a / (2 * C) * q k ^ 2 ≤ ‖c‖ - ‖c + a • z‖ := by
                have hp : (‖c‖ - ‖c + a • z‖) * (‖c‖ + ‖c + a • z‖) ≤
                    (‖c‖ - ‖c + a • z‖) * (2 * C) := by
                  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hbn)
                  have hck : ‖c‖ ≤ C := hc k
                  linarith only [hck, hbn]
                have hp' : a * q k ^ 2 ≤ (‖c‖ - ‖c + a • z‖) * (2 * C) := by
                  linarith only [hb, hp]
                rw [div_mul_eq_mul_div]
                exact (div_le_iff₀ (by positivity : 0 < 2 * C)).2 hp' 
              have hcauchy := (hrun k).2.2.2.2.1 a ⟨ha.le, haω⟩
              change A.εv * (‖c‖ - ‖c + a • z‖) ≤ red k at hcauchy
              have := mul_le_mul_of_nonneg_left hr hεv.le
              simpa only [mul_div_assoc, mul_assoc] using this.trans hcauchy
            have hred0 : ∀ k, 0 ≤ red k := by
              intro k
              exact le_trans (by positivity) (hred k)
            have hvred : ∀ k, (A.εv * a / (2 * C * A.ω ^ 2)) * ‖R.v k‖ ^ 2 ≤ red k := by
              intro k
              have hvk := hvbound k
              have hvk' : ‖R.v k‖ ^ 2 ≤ A.ω ^ 2 * q k ^ 2 := by
                exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hω.le (norm_nonneg _))).2 hvk |>.trans_eq (by ring)
              have h := mul_le_mul_of_nonneg_left hvk' (show 0 ≤ A.εv * a / (2 * C * A.ω ^ 2) by positivity)
              have hr := hred k
              have he : A.εv * a / (2 * C * A.ω ^ 2) * (A.ω ^ 2 * q k ^ 2) =
                A.εv * a / (2 * C) * q k ^ 2 := by field_simp
              rw [he] at h
              exact h.trans hr
            have hredD : ∀ k, red k = ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖ := by
              intro k
              simp [hd, map_add, hJu, red]
            have hred_vzero : ∀ k, red k = 0 → R.v k = 0 := by
              intro k hk
              have hr := hvred k
              rw [hk] at hr
              have hv0 : ‖R.v k‖ ^ 2 = 0 := by
                have hcoef : 0 < A.εv * a / (2 * C * A.ω ^ 2) := by positivity
                nlinarith only [hr, sq_nonneg ‖R.v k‖, hcoef]
              exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)
            have hdenred : ∀ k, 0 < ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ → 0 < red k := by
              intro k hk
              by_contra hn
              have hr : red k = 0 := le_antisymm (le_of_not_gt hn) (hred0 k)
              have hz := hred_vzero k hr
              have hs := hstation k
              rw [hz, map_zero, inner_zero_right] at hs
              have hd' : R.d k = R.u k := by simp [hd, hz]
              rw [hd', real_inner_comm (R.u k) (R.g k)] at hk
              linarith only [hs, hk]
            have hτstep : ∀ k, 0 < prev R.τ A.τ₀ k →
                0 < R.τ k ∧ R.τ k ≤ prev R.τ A.τ₀ k ∧
                R.τ k * ζH * ‖R.u k‖ ^ 2 + A.σ * red k ≤
                  deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              intro k hp
              by_cases hz : R.d k = 0
              · have ht := (hrun k).2.2.2.2.2.2.2.2.1 hz
                have hs := hdsq k
                rw [hz, norm_zero, zero_pow (by decide)] at hs
                have hu0 : R.u k = 0 := norm_eq_zero.mp (by nlinarith only [hs, sq_nonneg ‖R.v k‖, norm_nonneg (R.u k)])
                have hr : red k = 0 := by simp [hredD, hz]
                refine ⟨ht.1 ▸ hp, le_of_eq ht.1, ?_⟩
                simp [deltaL, hz, hu0, hr]
              · have ht := ((hrun k).2.2.2.2.2.2.2.2.2.1 hz).1
                let b := ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ
                have hmain : ∀ t : ℝ, 0 < t → t * b ≤ (1 - A.σ) * red k →
                    t * ζH * ‖R.u k‖ ^ 2 + A.σ * red k ≤
                    deltaL P (R.x k) t (R.g k) (R.d k) := by
                  intro t ht hb
                  have hc := mul_le_mul_of_nonneg_left (hucoerc k) ht.le
                  rw [deltaL]
                  have hr := hredD k
                  dsimp [b] at hb
                  linarith only [hc, hb, hr]
                by_cases hb : b ≤ 0
                · have he := ht.1 hb
                  refine ⟨he ▸ hp, le_of_eq he, hmain _ (he ▸ hp) ?_⟩
                  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (he ▸ hp.le) hb)
                    (mul_nonneg (sub_nonneg.mpr hσ1.le) (hred0 k))
                · have hb' : 0 < b := lt_of_not_ge hb
                  have hr := hdenred k hb'
                  let t := (1 - A.σ) * red k / b
                  have htpos : 0 < t := by dsimp [t]; positivity
                  have htr := ht.2 hb'
                  rw [← hredD] at htr
                  change (prev R.τ A.τ₀ k ≤ t → R.τ k = prev R.τ A.τ₀ k) ∧
                    (t < prev R.τ A.τ₀ k → R.τ k = min ((1 - A.ετ) * prev R.τ A.τ₀ k) t) at htr
                  have hτ : 0 < R.τ k ∧ R.τ k ≤ prev R.τ A.τ₀ k ∧ R.τ k ≤ t := by
                    by_cases hpt : prev R.τ A.τ₀ k ≤ t
                    · rw [htr.1 hpt]; exact ⟨hp, le_rfl, hpt⟩
                    · rw [htr.2 (lt_of_not_ge hpt)]
                      refine ⟨lt_min (mul_pos (sub_pos.mpr hετ1) hp) htpos, ?_, min_le_right _ _⟩
                      exact (min_le_left _ _).trans (by nlinarith only [hετ, hp])
                  refine ⟨hτ.1, hτ.2.1, hmain _ hτ.1 ?_⟩
                  exact (le_div_iff₀ hb').mp hτ.2.2
            have hτ : ∀ k, 0 < R.τ k ∧ R.τ k ≤ A.τ₀ := by
              intro k
              induction k with
              | zero => exact ⟨(hτstep 0 hτ₀).1, (hτstep 0 hτ₀).2.1⟩
              | succ k ih =>
                have h := hτstep (k + 1) ih.1
                exact ⟨h.1, h.2.1.trans ih.2⟩
            have hτprev : ∀ k, 0 < prev R.τ A.τ₀ k := by
              intro k; cases k with
              | zero => exact hτ₀
              | succ k => exact (hτ k).1
            have hδ : ∀ k, R.τ k * ζH * ‖R.u k‖ ^ 2 + A.σ * red k ≤
                deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := fun k => (hτstep k (hτprev k)).2.2
            have hδ0 : ∀ k, 0 ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              intro k
              exact le_trans (add_nonneg (mul_nonneg (mul_nonneg (hτ k).1.le hζH.le) (sq_nonneg _)) (mul_nonneg hσ.le (hred0 k))) (hδ k)
            have hbil : ∀ k (z w : E n), |⟪z, R.H k w⟫_ℝ| ≤ κH * ‖z‖ * ‖w‖ := by
              intro k z w
              calc
                _ ≤ ‖z‖ * ‖R.H k w‖ := abs_real_inner_le_norm z (R.H k w)
                _ ≤ ‖z‖ * (κH * ‖w‖) := mul_le_mul_of_nonneg_left
                  ((R.H k).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right (hH k).2.1 (norm_nonneg w))) (norm_nonneg z)
                _ = _ := by ring
            have hquadratic : ∀ k, ζH ^ 2 * ‖R.u k‖ ^ 2 ≤
                2 * ζH * ⟪R.d k, R.H k (R.d k)⟫_ℝ +
                  (2 * ζH * κH + 4 * κH ^ 2) * ‖R.v k‖ ^ 2 := by
              intro k
              have hdH : ⟪R.d k, R.H k (R.d k)⟫_ℝ =
                  ⟪R.v k, R.H k (R.v k)⟫_ℝ + ⟪R.v k, R.H k (R.u k)⟫_ℝ +
                  ⟪R.u k, R.H k (R.v k)⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ := by
                rw [hd]; simp only [map_add, inner_add_left, inner_add_right]; ring
              have h1 := neg_le_abs ⟪R.v k, R.H k (R.v k)⟫_ℝ |>.trans (hbil k (R.v k) (R.v k))
              have h2 := neg_le_abs ⟪R.v k, R.H k (R.u k)⟫_ℝ |>.trans (hbil k (R.v k) (R.u k))
              have h3 := neg_le_abs ⟪R.u k, R.H k (R.v k)⟫_ℝ |>.trans (hbil k (R.u k) (R.v k))
              have h4 : ζH * ‖R.u k‖ ^ 2 ≤ ⟪R.d k, R.H k (R.d k)⟫_ℝ +
                  κH * ‖R.v k‖ ^ 2 + 2 * κH * ‖R.v k‖ * ‖R.u k‖ := by
                linarith only [hucoerc k, hdH, h1, h2, h3]
              have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * ζH by positivity)
              linarith only [h5, sq_nonneg (ζH * ‖R.u k‖ - 2 * κH * ‖R.v k‖)]
            let T : ℝ := (8 * ζH * κH + 16 * κH ^ 2) / ζH ^ 2 + 1
            have hT : 0 < T := by dsimp [T]; positivity
            have hforbid : ∀ k, T ≤ prev R.χ A.χ₀ k → prev R.ζ A.ζ₀ k ≤ ζH / 2 → ¬ Cond15 A R k := by
              intro k hχ hζ ⟨htang, hneg⟩
              have h1 := mul_le_mul_of_nonneg_right hχ (sq_nonneg ‖R.v k‖)
              have h2 := mul_le_mul_of_nonneg_right hζ (sq_nonneg ‖R.u k‖)
              have h3 : ζH ^ 2 * T = 8 * ζH * κH + 16 * κH ^ 2 + ζH ^ 2 := by
                dsimp [T]; field_simp <;> ring
              have h4 := mul_le_mul_of_nonneg_left (h1.trans htang) (sq_nonneg ζH)
              have h5 := mul_lt_mul_of_pos_left hneg (show 0 < 4 * ζH by positivity)
              have h6 := mul_le_mul_of_nonneg_left h2 hζH.le
              have h7 := hquadratic k
              rw [← mul_assoc, h3] at h4
              linarith only [h4, h5, h6, h7, mul_nonneg (sq_nonneg ζH) (sq_nonneg ‖R.u k‖),
                mul_nonneg (sq_nonneg ζH) (sq_nonneg ‖R.v k‖)]
            let upd : ℕ → Prop := fun k => R.d k ≠ 0 ∧ Cond15 A R k
            let cnt : ℕ → ℕ := Nat.rec 0 (fun k t => if upd k then t + 1 else t)
            have hcnt : ∀ k, cnt (k + 1) = if upd k then cnt k + 1 else cnt k := fun k => rfl
            have hscalar : ∀ k,
                R.χ k = prev R.χ A.χ₀ k * (if upd k then 1 + A.εχ else 1) ∧
                R.ζ k = prev R.ζ A.ζ₀ k * (if upd k then 1 - A.εζ else 1) := by
              intro k
              by_cases hd0 : R.d k = 0
              · have h := (hrun k).2.2.2.2.2.2.2.2.1 hd0
                simp [upd, hd0, h.2.1, h.2.2.1]
              · have h := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).2.1
                by_cases h15 : Cond15 A R k
                · simpa [upd, hd0, h15, mul_comm] using h.1 h15
                · simpa [upd, hd0, h15] using h.2 h15
            have hform : ∀ k,
                prev R.χ A.χ₀ k = A.χ₀ * (1 + A.εχ) ^ cnt k ∧
                prev R.ζ A.ζ₀ k = A.ζ₀ * (1 - A.εζ) ^ cnt k := by
              intro k
              induction k with
              | zero => simp [prev, cnt]
              | succ k ih =>
                change R.χ k = _ ∧ R.ζ k = _
                rw [(hscalar k).1, (hscalar k).2, ih.1, ih.2, hcnt]
                split_ifs <;> simp [pow_succ, mul_assoc]
            have hpowχ : Tendsto (fun l : ℕ => A.χ₀ * (1 + A.εχ) ^ l) atTop atTop :=
              (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).const_mul_atTop hχ₀
            have hpowζ : Tendsto (fun l : ℕ => A.ζ₀ * (1 - A.εζ) ^ l) atTop (nhds 0) := by
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - A.εζ)
                (by linarith : 1 - A.εζ < 1)).const_mul A.ζ₀
            obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ l ≥ N,
                T ≤ A.χ₀ * (1 + A.εχ) ^ l ∧ A.ζ₀ * (1 - A.εζ) ^ l ≤ ζH / 2 := by
              exact eventually_atTop.mp ((hpowχ.eventually (eventually_ge_atTop T)).and
                (hpowζ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ζH / 2))))
            have hcntbound : ∀ k, cnt k ≤ N := by
              intro k
              induction k with
              | zero => simp [cnt]
              | succ k ih =>
                rw [hcnt]
                split_ifs with hup
                · have hk : cnt k < N := by
                    apply lt_of_not_ge
                    intro hn
                    have hbig := hN (cnt k) (by omega)
                    exact hforbid k ((hform k).1 ▸ hbig.1) ((hform k).2 ▸ hbig.2) hup.2
                  omega
                · exact ih
            let χmax : ℝ := A.χ₀ * (1 + A.εχ) ^ N
            have hχmax : 0 < χmax := by dsimp [χmax]; positivity
            have hχbound : ∀ k, R.χ k ≤ χmax := by
              intro k
              have hf := (hform (k + 1)).1
              change R.χ k = _ at hf
              rw [hf]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (hcntbound (k + 1))) hχ₀.le
            let B : ℝ := A.εv * a / (2 * C * A.ω ^ 2)
            have hB : 0 < B := by dsimp [B]; positivity
            let b : ℝ := min ζH (A.σ * B / A.τ₀)
            have hb : 0 < b := lt_min hζH (by positivity)
            have hδτ : ∀ k, R.τ k * b * ‖R.d k‖ ^ 2 ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              intro k
              have h1 : R.τ k * b ≤ R.τ k * ζH := mul_le_mul_of_nonneg_left (min_le_left _ _) (hτ k).1.le
              have h2 : R.τ k * b ≤ A.σ * B := calc
                R.τ k * b ≤ A.τ₀ * b := mul_le_mul_of_nonneg_right (hτ k).2 hb.le
                _ ≤ A.σ * B := by
                  have := (le_div_iff₀ hτ₀).mp (min_le_right ζH (A.σ * B / A.τ₀))
                  simpa [mul_comm] using this
              have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖R.u k‖)
              have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖R.v k‖)
              have h5 := mul_le_mul_of_nonneg_left (hvred k) hσ.le
              rw [hdsq]
              change A.σ * (B * ‖R.v k‖ ^ 2) ≤ A.σ * red k at h5
              linarith only [h3, h4, h5, hδ k]
            let bn : ℝ := A.σ * B / (1 + χmax)
            have hbn : 0 < bn := by dsimp [bn]; positivity
            let ell : ℝ := min b bn
            have hell : 0 < ell := lt_min hb hbn
            have htrial : ∀ k, R.d k ≠ 0 → ell ≤ xiTrial P R k := by
              intro k hd0
              have hn : 0 < ‖R.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
              dsimp [xiTrial]
              split_ifs with htang
              · apply (le_div_iff₀ (mul_pos (hτ k).1 hn)).2
                have h := mul_le_mul_of_nonneg_right (min_le_left b bn) (mul_nonneg (hτ k).1.le hn.le)
                linarith only [h, hδτ k]
              · apply (le_div_iff₀ hn).2
                have ht : ‖R.u k‖ ^ 2 ≤ χmax * ‖R.v k‖ ^ 2 :=
                  (le_of_lt (lt_of_not_ge htang)).trans (mul_le_mul_of_nonneg_right (hχbound k) (sq_nonneg _))
                have h1 : ‖R.d k‖ ^ 2 ≤ (1 + χmax) * ‖R.v k‖ ^ 2 := by
                  rw [hdsq]; linarith only [ht]
                have h2 := mul_le_mul_of_nonneg_left h1 hbn.le
                have h3 : bn * (1 + χmax) = A.σ * B := by dsimp [bn]; field_simp
                have h4 := mul_le_mul_of_nonneg_right (min_le_right b bn) hn.le
                have h5 := mul_le_mul_of_nonneg_left (hvred k) hσ.le
                have h6 : 0 ≤ R.τ k * ζH * ‖R.u k‖ ^ 2 := by have := (hτ k).1; positivity
                rw [← mul_assoc, h3] at h2
                linarith only [h2, h4, h5, h6, hδ k]
            let ξmin : ℝ := min A.ξ₀ ((1 - A.εξ) * ell)
            have hξmin : 0 < ξmin := lt_min hξ₀ (mul_pos (sub_pos.mpr hεξ1) hell)
            have hξstep : ∀ k, ξmin ≤ prev R.ξ A.ξ₀ k → prev R.ξ A.ξ₀ k ≤ A.ξ₀ →
                ξmin ≤ R.ξ k ∧ R.ξ k ≤ prev R.ξ A.ξ₀ k ∧
                (R.d k ≠ 0 → R.ξ k ≤ xiTrial P R k) := by
              intro k hlo hhi
              by_cases hd0 : R.d k = 0
              · have he := ((hrun k).2.2.2.2.2.2.2.2.1 hd0).2.2.2.1
                exact ⟨he ▸ hlo, le_of_eq he, fun hn => (hn hd0).elim⟩
              · have hr := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).2.2.1
                by_cases hle : prev R.ξ A.ξ₀ k ≤ xiTrial P R k
                · rw [hr.1 hle]; exact ⟨hlo, le_rfl, fun _ => hle⟩
                · have hlt := lt_of_not_ge hle
                  rw [hr.2 hlt]
                  have hlow : ξmin ≤ (1 - A.εξ) * prev R.ξ A.ξ₀ k :=
                    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ((htrial k hd0).trans hlt.le) (sub_nonneg.mpr hεξ1.le))
                  have hlow' : ξmin ≤ xiTrial P R k := calc
                    ξmin ≤ (1 - A.εξ) * ell := min_le_right _ _
                    _ ≤ ell := by nlinarith only [hεξ, hell]
                    _ ≤ _ := htrial k hd0
                  refine ⟨le_min hlow hlow', ?_, fun _ => min_le_right _ _⟩
                  exact (min_le_left _ _).trans (by have hp := hξmin.trans_le hlo; nlinarith only [hεξ, hp])
            have hξ : ∀ k, ξmin ≤ R.ξ k ∧ R.ξ k ≤ A.ξ₀ := by
              intro k
              induction k with
              | zero =>
                have h := hξstep 0 (min_le_left _ _) le_rfl
                exact ⟨h.1, h.2.1⟩
              | succ k ih =>
                have h := hξstep (k + 1) ih.1 ih.2
                exact ⟨h.1, h.2.1.trans ih.2⟩
            have hξtrial : ∀ k, R.d k ≠ 0 → R.ξ k ≤ xiTrial P R k := by
              intro k
              cases k with
              | zero => exact (hξstep 0 (min_le_left _ _) le_rfl).2.2
              | succ k => exact (hξstep (k + 1) (hξ k).1 (hξ k).2).2.2
            have hdenom : ∀ k, 0 < R.τ k * A.L + A.Γ := by
              intro k; have := (hτ k).1; positivity
            have hlo : ∀ k, 0 < projLo A R k ∧ projLo A R k ≤ 1 := by
              intro k
              have hξp : 0 < R.ξ k := hξmin.trans_le (hξ k).1
              have hnum : 0 < 2 * (1 - A.η) * β := by have := hβcond.1; positivity
              have hnum' : 2 * (1 - A.η) * β * A.ξ₀ * max A.τ₀ 1 ≤ A.Γ :=
                by simpa using (div_le_iff₀ hΓ).mp hβcond.2.2.2
              have hden : A.Γ ≤ R.τ k * A.L + A.Γ := by have := (hτ k).1; linarith only [mul_nonneg (hτ k).1.le hL.le]
              dsimp [projLo]
              rw [hβ]
              split_ifs with hdom
              · refine ⟨div_pos (by have := (hτ k).1; positivity) (hdenom k), ?_⟩
                apply (div_le_one (hdenom k)).2
                have hprod : R.ξ k * R.τ k ≤ A.ξ₀ * max A.τ₀ 1 :=
                  mul_le_mul (hξ k).2 ((hτ k).2.trans (le_max_left _ _)) (hτ k).1.le hξ₀.le
                have h := mul_le_mul_of_nonneg_left hprod hnum.le
                linarith only [h, hnum', hden]
              · refine ⟨div_pos (by positivity) (hdenom k), ?_⟩
                apply (div_le_one (hdenom k)).2
                have hprod : R.ξ k ≤ A.ξ₀ * max A.τ₀ 1 := calc
                  _ ≤ A.ξ₀ := (hξ k).2
                  _ ≤ _ := le_mul_of_one_le_right hξ₀.le (le_max_right _ _)
                have h := mul_le_mul_of_nonneg_left hprod hnum.le
                linarith only [h, hnum', hden]
            have hα : ∀ k, 0 < R.α k ∧ R.α k ≤ 1 ∧
                (R.d k ≠ 0 → R.α k ≤ alphaSuff P A R k ∧ projLo A R k ≤ R.α k) := by
              intro k
              by_cases hd0 : R.d k = 0
              · rw [((hrun k).2.2.2.2.2.2.2.2.1 hd0).2.2.2.2]
                exact ⟨zero_lt_one, le_rfl, fun hn => (hn hd0).elim⟩
              · have hαrule := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).2.2.2
                have hn : 0 < ‖R.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
                have hlow : projLo A R k ≤ alphaSuff P A R k := by
                  apply le_min _ (hlo k).2
                  have htrial' := hξtrial k hd0
                  have hfac : 0 < 2 * (1 - A.η) * R.β k := by have := (hrun k).1.1; positivity
                  dsimp [xiTrial] at htrial'
                  dsimp [projLo]
                  split_ifs with hdom
                  · rw [if_pos hdom] at htrial'
                    have h1 := (le_div_iff₀ (mul_pos (hτ k).1 hn)).mp htrial'
                    have h2 := mul_le_mul_of_nonneg_left h1 hfac.le
                    apply (div_le_div_iff₀ (hdenom k) (mul_pos (hdenom k) hn)).2
                    linarith only [mul_le_mul_of_nonneg_right h2 (hdenom k).le]
                  · rw [if_neg hdom] at htrial'
                    have h1 := (le_div_iff₀ hn).mp htrial'
                    have h2 := mul_le_mul_of_nonneg_left h1 hfac.le
                    apply (div_le_div_iff₀ (hdenom k) (mul_pos (hdenom k) hn)).2
                    linarith only [mul_le_mul_of_nonneg_right h2 (hdenom k).le]
                have hhi : projLo A R k ≤ projHi A R k := by dsimp [projHi]; linarith only [mul_nonneg hθ (sq_nonneg (R.β k))]
                have he : R.α k = min (alphaSuff P A R k) (projHi A R k) := by
                  rw [hαrule, proj, max_eq_right (le_min hlow hhi)]
                rw [he]
                have hlow' := le_min hlow hhi
                exact ⟨(hlo k).1.trans_le hlow', (min_le_left _ _).trans (min_le_right _ _),
                  fun _ => ⟨min_le_left _ _, hlow'⟩⟩
            have htaylor : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
                (f : E n → F) (D : E n → E n →L[ℝ] F) (L : ℝ), 0 ≤ L →
                (∀ x ∈ X, HasFDerivAt f (D x) x) →
                (∀ x ∈ X, ∀ y ∈ X, ‖D x - D y‖ ≤ L * ‖x - y‖) →
                ∀ x ∈ X, ∀ y ∈ X, ‖f y - f x - D x (y - x)‖ ≤ L / 2 * ‖y - x‖ ^ 2 := by
              intro F _ _ f D L hL' hf hD x hxx y hyy
              let v := y - x
              let p : ℝ → E n := fun t => x + t • v
              let e : ℝ → F := fun t => f (p t) - f x - t • D x v
              have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ X :=
                fun t ht => hconv.add_smul_sub_mem hxx hyy ht
              have hp' : ∀ t : ℝ, HasDerivAt p v t := by
                intro t
                simpa [p] using ((hasDerivAt_id t).smul_const v).const_add x
              have he' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                  HasDerivAt e ((D (p t) - D x) v) t := by
                intro t ht
                have hcomp := (hf (p t) (hp t ht)).comp_hasDerivAt t (hp' t)
                convert! (hcomp.sub_const (f x)).sub ((hasDerivAt_id t).smul_const (D x v)) using 1 <;>
                  simp [sub_apply]
              have hecont : ContinuousOn e (Set.Icc (0 : ℝ) 1) :=
                fun t ht => (he' t ht).continuousAt.continuousWithinAt
              have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
                  ‖(D (p t) - D x) v‖ ≤ L * ‖v‖ ^ 2 * t := by
                intro t ht
                have h1 := hD (p t) (hp t ⟨ht.1, ht.2.le⟩) x hxx
                have hnorm : ‖p t - x‖ = t * ‖v‖ := by
                  simp [p, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
                rw [hnorm] at h1
                calc
                  _ ≤ ‖D (p t) - D x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
                  _ ≤ (L * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
                  _ = _ := by ring
              have hB' : ∀ t : ℝ, HasDerivAt (fun s : ℝ => L / 2 * ‖v‖ ^ 2 * s ^ 2)
                  (L * ‖v‖ ^ 2 * t) t := by
                intro t
                convert! ((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖v‖ ^ 2) using 1 <;> simp <;> ring
              have he0 : ‖e 0‖ ≤ L / 2 * ‖v‖ ^ 2 * 0 ^ 2 := by simp [e, p]
              have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hecont
                (fun t ht => (he' t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) he0 hB' hbound (x := 1) ⟨zero_le_one, le_rfl⟩
              simpa [e, p, v] using h
            have hdf : ∀ x ∈ X, HasFDerivAt P.f ((InnerProductSpace.toDual ℝ (E n)) (P.grad x)) x := by
              intro x hxx
              exact ((hfd.differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds hxx)).hasGradientAt.hasFDerivAt
            have hdc : ∀ x ∈ X, HasFDerivAt P.c (P.J x) x := by
              intro x hxx
              exact ((hcd.differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds hxx)).hasFDerivAt
            have hflin : ∀ x ∈ X, ∀ y ∈ X,
                P.f y ≤ P.f x + ⟪P.grad x, y - x⟫_ℝ + A.L / 2 * ‖y - x‖ ^ 2 := by
              intro x hxx y hyy
              have hD : ∀ x ∈ X, ∀ y ∈ X,
                  ‖(InnerProductSpace.toDual ℝ (E n)) (P.grad x) - (InnerProductSpace.toDual ℝ (E n)) (P.grad y)‖ ≤ A.L * ‖x - y‖ := by
                intro x hxx y hyy
                rw [← map_sub, (InnerProductSpace.toDual ℝ (E n)).norm_map]
                exact hglip x hxx y hyy
              have h := htaylor P.f _ A.L hL.le hdf hD x hxx y hyy
              rw [Real.norm_eq_abs] at h
              have h' := (le_abs_self _).trans h
              change P.f y - P.f x - ⟪P.grad x, y - x⟫_ℝ ≤ _ at h'
              linarith only [h']
            have hclin : ∀ x ∈ X, ∀ y ∈ X,
                ‖P.c y - P.c x - P.J x (y - x)‖ ≤ A.Γ / 2 * ‖y - x‖ ^ 2 :=
              htaylor P.c P.J A.Γ hΓ.le hdc hJlip
            have hdescent : ∀ k,
                merit P (R.x k) (R.τ k) - merit P (R.x (k + 1)) (R.τ k) ≥
                  A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
              intro k
              have hxnext := (hrun k).2.2.2.2.2.2.2.2.2.2
              have hs : R.x (k + 1) - R.x k = R.α k • R.d k := by rw [hxnext]; abel
              have hf := hflin (R.x k) (hx k) (R.x (k + 1)) (hx (k + 1))
              have hc' := hclin (R.x k) (hx k) (R.x (k + 1)) (hx (k + 1))
              rw [hs, inner_smul_right, ← hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos (hα k).1] at hf
              rw [hs, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hα k).1] at hc'
              have hn : ‖P.c (R.x (k + 1))‖ ≤ ‖P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)‖ +
                  A.Γ / 2 * (R.α k * ‖R.d k‖) ^ 2 := by
                have h := norm_le_norm_add_norm_sub
                  (P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)) (P.c (R.x (k + 1)))
                have he : P.c (R.x (k + 1)) - (P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)) =
                  P.c (R.x (k + 1)) - P.c (R.x k) - R.α k • P.J (R.x k) (R.d k) := by abel
                rw [norm_sub_rev (P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)) (P.c (R.x (k + 1))), he] at h
                linarith only [h, hc']
              have hconvnorm : ‖P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)‖ ≤
                  (1 - R.α k) * ‖P.c (R.x k)‖ + R.α k * ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖ := by
                have he : P.c (R.x k) + R.α k • P.J (R.x k) (R.d k) =
                    (1 - R.α k) • P.c (R.x k) + R.α k • (P.c (R.x k) + P.J (R.x k) (R.d k)) := by
                  module
                rw [he]
                calc
                  _ ≤ ‖(1 - R.α k) • P.c (R.x k)‖ + ‖R.α k • (P.c (R.x k) + P.J (R.x k) (R.d k))‖ := norm_add_le _ _
                  _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hα k).2.1), abs_of_pos (hα k).1]
              have hmodel : merit P (R.x (k + 1)) (R.τ k) ≤ merit P (R.x k) (R.τ k) -
                  R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) +
                  (R.τ k * A.L + A.Γ) / 2 * (R.α k * ‖R.d k‖) ^ 2 := by
                have h1 := mul_le_mul_of_nonneg_left hf (hτ k).1.le
                dsimp [merit, deltaL]
                linarith only [h1, hn, hconvnorm]
              by_cases hd0 : R.d k = 0
              · simpa [hd0, deltaL] using hmodel
              · have ha' := (hα k).2.2 hd0 |>.1
                have ha'' : R.α k ≤ 2 * (1 - A.η) * R.β k *
                    deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) /
                    ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) := ha'.trans (min_le_left _ _)
                have hn : 0 < ‖R.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
                have hb := (le_div_iff₀ (mul_pos (hdenom k) hn)).mp ha''
                have hβδ := mul_le_mul_of_nonneg_right (hrun k).1.2
                  (show 0 ≤ 2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) from
                    mul_nonneg (by linarith) (hδ0 k))
                have hb' : (R.τ k * A.L + A.Γ) * R.α k * ‖R.d k‖ ^ 2 ≤
                    2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
                  linarith only [hb, hβδ]
                have hb'' := mul_le_mul_of_nonneg_right hb' (hα k).1.le
                linarith only [hmodel, hb'']
            obtain ⟨fInf, hfInf⟩ := hflow
            have hfInfk : ∀ k, fInf ≤ P.f (R.x k) := fun k => hfInf ⟨R.x k, hx k, rfl⟩
            let s : ℕ → ℝ := fun k => R.τ k * (P.f (R.x k) - fInf) + ‖P.c (R.x k)‖
            have hs0 : ∀ k, 0 ≤ s k := by
              intro k
              exact add_nonneg (mul_nonneg (hτ k).1.le (sub_nonneg.mpr (hfInfk k))) (norm_nonneg _)
            have hsdec : ∀ k, A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) ≤ s k - s (k + 1) := by
              intro k
              have hτnext := (hτstep (k + 1) (hτ k).1).2.1
              change R.τ (k + 1) ≤ R.τ k at hτnext
              have h := mul_le_mul_of_nonneg_right hτnext (sub_nonneg.mpr (hfInfk (k + 1)))
              have hd' := hdescent k
              dsimp [merit] at hd'
              dsimp [s]
              linarith only [h, hd']
            have hsanti : Antitone s := antitone_nat_of_succ_le (fun k => by
              have hp : 0 ≤ A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) :=
                mul_nonneg (mul_nonneg hη.le (hα k).1.le) (hδ0 k)
              linarith only [hsdec k, hp])
            have hsconv : Tendsto s atTop (nhds (⨅ k, s k)) :=
              tendsto_atTop_ciInf hsanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hs0 k⟩
            have hsinf : ∀ k, (⨅ l, s l) ≤ s k :=
              fun k => ciInf_le ⟨0, by rintro _ ⟨l, rfl⟩; exact hs0 l⟩ k
            have hsdiff : Tendsto (fun k => s k - s (k + 1)) atTop (nhds 0) := by
              simpa using hsconv.sub (hsconv.comp (tendsto_add_atTop_nat 1))
            let r : ℝ := A.η * A.σ * (A.εv * a / (2 * C))
            have hr : 0 < r := by dsimp [r]; positivity
            have hcost : ∀ k, r * R.α k * q k ^ 2 ≤ s k - s (k + 1) := by
              intro k
              have h1 := mul_le_mul_of_nonneg_left (hred k) hσ.le
              have h2 : A.σ * red k ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
                have hp : 0 ≤ R.τ k * ζH * ‖R.u k‖ ^ 2 := by have := (hτ k).1; positivity
                linarith only [hδ k, hp]
              have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hη.le (hα k).1.le)
              dsimp [r]
              linarith only [h3, hsdec k]
            let D : ℝ := A.ω * (J * C) + (G + κH * (A.ω * (J * C))) / ζH
            have hD : 0 < D := by dsimp [D]; positivity
            have hdBound : ∀ k, ‖R.d k‖ ≤ D := by
              intro k
              rw [hd]
              exact (norm_add_le _ _).trans (add_le_add (hv k) (hu k))
            have hcLip : ∀ x ∈ X, ∀ y ∈ X, ‖P.c y - P.c x‖ ≤ J * ‖y - x‖ := by
              intro x hxx y hyy
              exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
                (fun z hz => (hdc z hz).hasFDerivWithinAt)
                (fun z hz => hJbound _ ⟨z, hz, rfl⟩) hconv hxx hyy
            have hqLip : ∀ i j, q i - q j ≤ (A.Γ * C + J ^ 2) * ‖R.x i - R.x j‖ := by
              intro i j
              let M := P.Jt (R.x i) - P.Jt (R.x j)
              have hM : ‖M‖ ≤ A.Γ * ‖R.x i - R.x j‖ := by
                dsimp [M, Problem.Jt]
                rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
                exact hJlip _ (hx i) _ (hx j)
              have he : P.Jt (R.x i) (P.c (R.x i)) - P.Jt (R.x j) (P.c (R.x j)) =
                  M (P.c (R.x i)) + P.Jt (R.x j) (P.c (R.x i) - P.c (R.x j)) := by
                simp [M, map_sub]
              have h1 : ‖M (P.c (R.x i))‖ ≤ (A.Γ * ‖R.x i - R.x j‖) * C :=
                (M.le_opNorm _).trans (mul_le_mul hM (hc i) (norm_nonneg _) (by positivity))
              have h2 : ‖P.Jt (R.x j) (P.c (R.x i) - P.c (R.x j))‖ ≤
                  J * (J * ‖R.x i - R.x j‖) := by
                have hJt : ‖P.Jt (R.x j)‖ ≤ J := by rw [Problem.Jt, ContinuousLinearMap.adjoint.norm_map]; exact hJk j
                exact (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul hJt (hcLip _ (hx j) _ (hx i)) (norm_nonneg _) hJ.le)
              have h := norm_sub_norm_le (P.Jt (R.x i) (P.c (R.x i))) (P.Jt (R.x j) (P.c (R.x j)))
              change q i - q j ≤ _ at h
              rw [he] at h
              have h3 := norm_add_le (M (P.c (R.x i))) (P.Jt (R.x j) (P.c (R.x i) - P.c (R.x j)))
              linarith only [h, h3, h1, h2]
            let K : ℝ := (A.Γ * C + J ^ 2) * D
            have hK : 0 < K := by dsimp [K]; positivity
            have hqstep : ∀ k, q k - q (k + 1) ≤ K * R.α k := by
              intro k
              have he : ‖R.x k - R.x (k + 1)‖ = R.α k * ‖R.d k‖ := by
                rw [norm_sub_rev, (hrun k).2.2.2.2.2.2.2.2.2.2, add_sub_cancel_left,
                  norm_smul, Real.norm_eq_abs, abs_of_pos (hα k).1]
              have h1 := hqLip k (k + 1)
              rw [he] at h1
              have h2 := mul_le_mul_of_nonneg_left (hdBound k)
                (show 0 ≤ (A.Γ * C + J ^ 2) * R.α k by have := (hα k).1; positivity)
              dsimp [K]
              linarith only [h1, h2]
            let M : ℝ := G * D + κH * D ^ 2 + 1
            have hM : 0 < M := by dsimp [M]; positivity
            have hdenBound : ∀ k, ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ ≤ M := by
              intro k
              have h1 := (real_inner_le_norm (R.g k) (R.d k)).trans
                (mul_le_mul (hg k) (hdBound k) (norm_nonneg _) hG.le)
              have huD : ‖R.u k‖ ≤ D := by
                have hv0 : 0 ≤ A.ω * (J * C) := by positivity
                dsimp [D]; linarith only [hu k, hv0]
              have h2 := le_abs_self ⟪R.u k, R.H k (R.u k)⟫_ℝ |>.trans (hbil k (R.u k) (R.u k))
              have h3 : κH * ‖R.u k‖ * ‖R.u k‖ ≤ κH * D ^ 2 := by
                have hsq := (sq_le_sq₀ (norm_nonneg _) hD.le).2 huD
                linarith only [mul_le_mul_of_nonneg_left hsq hκH.le]
              dsimp [M]; linarith only [h1, h2, h3]
            have hτlower : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ k,
                ε ≤ q k → min t (prev R.τ A.τ₀ k) ≤ R.τ k := by
              intro ε hε
              let t0 : ℝ := (1 - A.σ) * (A.εv * a / (2 * C)) * ε ^ 2 / M
              have ht0 : 0 < t0 := by dsimp [t0]; positivity
              refine ⟨(1 - A.ετ) * t0, mul_pos (sub_pos.mpr hετ1) ht0, ?_⟩
              intro k hq
              by_cases hd0 : R.d k = 0
              · rw [((hrun k).2.2.2.2.2.2.2.2.1 hd0).1]; exact min_le_right _ _
              · have ht := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).1
                by_cases hden : ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ ≤ 0
                · rw [ht.1 hden]; exact min_le_right _ _
                · have hden' := lt_of_not_ge hden
                  have htriallow : t0 ≤ (1 - A.σ) * red k /
                      (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ) := by
                    have hsq := (sq_le_sq₀ hε.le (show 0 ≤ q k from norm_nonneg _)).2 hq
                    have hred' := mul_le_mul_of_nonneg_left hsq
                      (show 0 ≤ A.εv * a / (2 * C) by positivity)
                    have hn := mul_le_mul_of_nonneg_left (hred'.trans (hred k)) (sub_nonneg.mpr hσ1.le)
                    dsimp [t0]
                    apply div_le_div₀ (mul_nonneg (sub_nonneg.mpr hσ1.le) (hred0 k)) _ hden' (hdenBound k)
                    simpa only [mul_assoc] using hn
                  have htr := ht.2 hden'
                  rw [← hredD] at htr
                  by_cases hle : prev R.τ A.τ₀ k ≤ (1 - A.σ) * red k /
                      (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ)
                  · rw [htr.1 hle]; exact min_le_right _ _
                  · have hlt := lt_of_not_ge hle
                    rw [htr.2 hlt]
                    apply le_min
                    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (htriallow.trans hlt.le) (sub_nonneg.mpr hετ1.le))
                    · exact (min_le_left _ _).trans ((by nlinarith only [hετ, ht0] : (1 - A.ετ) * t0 ≤ t0).trans htriallow)
            have hαlower : ∀ t : ℝ, 0 < t → ∃ α : ℝ, 0 < α ∧ ∀ k, t ≤ R.τ k → α ≤ R.α k := by
              intro t ht
              let α := min 1 (2 * (1 - A.η) * β * ξmin * min t 1 / (A.τ₀ * A.L + A.Γ))
              have hαp : 0 < α := by dsimp [α]; have := hβcond.1; positivity
              refine ⟨α, hαp, ?_⟩
              intro k htk
              by_cases hd0 : R.d k = 0
              · rw [((hrun k).2.2.2.2.2.2.2.2.1 hd0).2.2.2.2]; exact min_le_left _ _
              · apply le_trans (min_le_right _ _) (le_trans ?_ ((hα k).2.2 hd0).2)
                dsimp [projLo]
                rw [hβ]
                have hden : R.τ k * A.L + A.Γ ≤ A.τ₀ * A.L + A.Γ :=
                  by linarith only [mul_le_mul_of_nonneg_right (hτ k).2 hL.le]
                have hξp : 0 < R.ξ k := hξmin.trans_le (hξ k).1
                have hτp := (hτ k).1
                have hfac : 0 ≤ 2 * (1 - A.η) * β := by have := hβcond.1; positivity
                split_ifs with hdom
                · apply div_le_div₀ (by positivity) _ (hdenom k) hden
                  have hprod := mul_le_mul (hξ k).1 ((min_le_left t 1).trans htk) (le_min ht.le zero_le_one) (hξmin.trans_le (hξ k).1).le
                  linarith only [mul_le_mul_of_nonneg_left hprod hfac]
                · apply div_le_div₀ (by positivity) _ (hdenom k) hden
                  have hprod : ξmin * min t 1 ≤ R.ξ k := calc
                    _ ≤ ξmin := mul_le_of_le_one_right hξmin.le (min_le_right _ _)
                    _ ≤ _ := (hξ k).1
                  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hfac
            have hsmall : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, q k < ε := by
              intro ε hε N
              by_contra hnot
              push Not at hnot
              obtain ⟨t, ht, htlow⟩ := hτlower ε hε
              let tmin := min t (prev R.τ A.τ₀ N)
              have htmin : 0 < tmin := lt_min ht (hτprev N)
              have htbound : ∀ k ≥ N, tmin ≤ R.τ k := by
                apply Nat.le_induction
                · exact htlow N (hnot N le_rfl)
                · intro k hk ih
                  have h := htlow (k + 1) (hnot (k + 1) (by omega))
                  exact (le_min (min_le_left _ _) ih).trans h
              obtain ⟨α, hαp, hαbound⟩ := hαlower tmin htmin
              have hpos : 0 < r * α * ε ^ 2 := by positivity
              have hlt := hsdiff.eventually (gt_mem_nhds hpos)
              obtain ⟨k, hkN, hklt⟩ := ((eventually_ge_atTop N).and hlt).exists
              have h1 := hαbound k (htbound k hkN)
              have h2 : ε ^ 2 ≤ q k ^ 2 := (sq_le_sq₀ hε.le (norm_nonneg _)).2 (hnot k hkN)
              have h3 : r * α * ε ^ 2 ≤ r * R.α k * q k ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 hr.le) h2 (sq_nonneg _) (mul_nonneg hr.le (hα k).1.le)
              linarith only [h3, hcost k, hklt]
            have hfull : Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) →
                EventualFullRank P R → Tendsto (fun k => ‖P.c (R.x k)‖) atTop (nhds 0) := by
              intro ht ⟨K, s, hs, hb⟩
              have ht' := ht.div_const s
              simp only [zero_div] at ht'
              apply squeeze_zero' (Eventually.of_forall (fun k => norm_nonneg _)) ?_ ht'
              filter_upwards [eventually_ge_atTop K] with k hk
              exact (le_div_iff₀ hs).2 (by simpa [mul_comm] using hb k hk (P.c (R.x k)))
            have hlimit : Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) := by
              change Tendsto q atTop (nhds 0)
              apply tendsto_order.2
              constructor
              · intro a ha
                exact Eventually.of_forall (fun k => ha.trans_le (norm_nonneg _))
              · intro ε hε
                let F : ℝ := K / (r * (ε / 2) ^ 2)
                have hF : 0 < F := by dsimp [F]; positivity
                have htail := hsconv.eventually (gt_mem_nhds (show (⨅ k, s k) < (⨅ k, s k) + ε / (2 * F) by exact lt_add_of_pos_right _ (by positivity)))
                obtain ⟨N, hN⟩ := eventually_atTop.mp htail
                refine eventually_atTop.mpr ⟨N, ?_⟩
                intro k hk
                by_contra hbad
                have hbad' : ε ≤ q k := le_of_not_gt hbad
                have hex : ∃ l : ℕ, k ≤ l ∧ q l < ε / 2 := hsmall (ε / 2) (by positivity) k
                let l : ℕ := Nat.find hex
                have hkl : k ≤ l := (Nat.find_spec hex).1
                have hql : q l < ε / 2 := (Nat.find_spec hex).2
                have hhigh : ∀ i, k ≤ i → i < l → ε / 2 ≤ q i := by
                  intro i hki hil
                  have hi := Nat.find_min hex hil
                  exact le_of_not_gt (fun hq => hi ⟨hki, hq⟩)
                have hstep : ∀ i, k ≤ i → i < l → q i - q (i + 1) ≤ F * (s i - s (i + 1)) := by
                  intro i hki hil
                  have hsq : (ε / 2) ^ 2 ≤ q i ^ 2 :=
                    (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 (hhigh i hki hil)
                  have hc' := (mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.le (hα i).1.le)).trans (hcost i)
                  calc
                    q i - q (i + 1) ≤ K * R.α i := hqstep i
                    _ = F * (r * R.α i * (ε / 2) ^ 2) := by dsimp [F]; field_simp <;> ring
                    _ ≤ F * (s i - s (i + 1)) := mul_le_mul_of_nonneg_left hc' hF.le
                have hinterval : ∀ j ≥ k, j ≤ l → q k - q j ≤ F * (s k - s j) := by
                  apply Nat.le_induction
                  · intro _; simp
                  · intro j hkj ih hjl
                    have hprev := ih (by omega)
                    have hnext := hstep j hkj (by omega)
                    linarith only [hprev, hnext]
                have hsum := hinterval l hkl le_rfl
                have htail' := hN k hk
                have hsend := hsinf l
                have hm : F * (s k - s l) < ε / 2 := by
                  have hgap : s k - s l < ε / (2 * F) := by linarith only [htail', hsend]
                  have hmul := mul_lt_mul_of_pos_left hgap hF
                  have he : F * (ε / (2 * F)) = ε / 2 := by field_simp
                  linarith only [hmul, he]
                linarith only [hbad', hql, hsum, hm]
            exact ⟨hlimit, hfull hlimit⟩
          exact H L18 L8 L20
