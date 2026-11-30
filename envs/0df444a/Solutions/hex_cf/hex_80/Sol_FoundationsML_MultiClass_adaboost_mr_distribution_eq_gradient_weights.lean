-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_distribution_eq_gradient_weights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:20:38.710953+00:00
-- url     : https://prove2.me/submissions/19916b26-d666-4fa7-991b-ad19deb5930a

import Definitions.hex_60.hex_14.Def_FoundationsML_MultiClass_AdaBoostMR

open FoundationsML.MultiClass

theorem solution {X : Type*} {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (S : Fin m → X) (y : Fin m → Fin (k + 1))
    (T : ℕ) (h : ℕ → X × Fin (k + 1) → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hne : ∀ t < T, 0 < MREpsPlus S y h t ∧ 0 < MREpsMinus S y h t) :
    ∀ t ≤ T, ∀ p : Fin m × Fin k, MRDist S y h t p =
      Real.exp (-MRDelta S y (MREnsemble S y h t) p) /
        ∑ q, Real.exp (-MRDelta S y (MREnsemble S y h t) q) := by
  intro t
  induction t with
  | zero =>
    intro _ p
    have hmk : (0 : ℝ) < m * k := by positivity
    simp [MRDist, MREnsemble, MRDelta, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  | succ t ih =>
    intro ht p
    have htT : t < T := by omega
    have ih' := ih (by omega)
    set D := MRDist S y h t with hDdef
    set F : ℝ := ∑ q, Real.exp (-MRDelta S y (MREnsemble S y h t) q) with hF
    have hFpos : 0 < F := by
      have : Nonempty (Fin m × Fin k) := ⟨(⟨0, hm⟩, ⟨0, hk⟩)⟩
      exact Finset.sum_pos (fun q _ => Real.exp_pos _) Finset.univ_nonempty
    set εp := MRWeighted D S y (h t) 2 with hεp
    set εm := MRWeighted D S y (h t) (-2) with hεm
    set ε0 := MRWeighted D S y (h t) 0 with hε0
    have hεp' : εp = MREpsPlus S y h t := rfl
    have hεm' : εm = MREpsMinus S y h t := rfl
    have hp0 : 0 < εp := hεp' ▸ (hne t htT).1
    have hm0 : 0 < εm := hεm' ▸ (hne t htT).2
    set α := (1 / 4) * Real.log (εp / εm) with hα
    -- the ensemble difference updates additively
    have hens : ∀ q, MRDelta S y (MREnsemble S y h (t + 1)) q =
        MRDelta S y (MREnsemble S y h t) q + α * MRDelta S y (h t) q := by
      intro q
      simp only [MRDelta, MREnsemble, Finset.sum_range_succ]
      rw [← hεp', ← hεm']
      ring
    -- Δ_t takes values in {-2, 0, 2}
    have hval : ∀ q, MRDelta S y (h t) q = 2 ∨ MRDelta S y (h t) q = -2 ∨
        MRDelta S y (h t) q = 0 := by
      intro q
      simp only [MRDelta]
      rcases hh t htT (S q.1, y q.1) with h1 | h1 <;>
        rcases hh t htT (S q.1, (y q.1).succAbove q.2) with h2 | h2 <;>
        rw [h1, h2] <;> norm_num
    -- normalizer identity
    have hea : Real.exp (-α * 2) = Real.sqrt (εm / εp) := by
      have : -α * 2 = Real.log (εm / εp) / 2 := by
        rw [hα, show εm / εp = (εp / εm)⁻¹ by rw [inv_div], Real.log_inv]; ring
      rw [this, ← Real.log_sqrt (div_pos hm0 hp0).le, Real.exp_log (Real.sqrt_pos.2 (div_pos hm0 hp0))]
    have heb : Real.exp (-α * -2) = Real.sqrt (εp / εm) := by
      have : -α * -2 = Real.log (εp / εm) / 2 := by rw [hα]; ring
      rw [this, ← Real.log_sqrt (div_pos hp0 hm0).le, Real.exp_log (Real.sqrt_pos.2 (div_pos hp0 hm0))]
    have hsplit : ∀ q, Real.exp (-α * MRDelta S y (h t) q) =
        (if MRDelta S y (h t) q = 2 then Real.exp (-α * 2) else 0) +
        (if MRDelta S y (h t) q = -2 then Real.exp (-α * -2) else 0) +
        (if MRDelta S y (h t) q = 0 then (1 : ℝ) else 0) := by
      intro q
      rcases hval q with hq | hq | hq <;> rw [hq] <;> norm_num
    have hZ : ∑ q, D q * Real.exp (-α * MRDelta S y (h t) q) = ε0 + 2 * Real.sqrt (εp * εm) := by
      simp only [hsplit, mul_add, Finset.sum_add_distrib]
      have e1 : ∑ q, D q * (if MRDelta S y (h t) q = 2 then Real.exp (-α * 2) else 0) =
          εp * Real.exp (-α * 2) := by
        rw [hεp, MRWeighted, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      have e2 : ∑ q, D q * (if MRDelta S y (h t) q = -2 then Real.exp (-α * -2) else 0) =
          εm * Real.exp (-α * -2) := by
        rw [hεm, MRWeighted, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      have e3 : ∑ q, D q * (if MRDelta S y (h t) q = 0 then (1 : ℝ) else 0) = ε0 := by
        rw [hε0, MRWeighted]
      rw [e1, e2, e3, hea, heb, Real.sqrt_div' _ hp0.le, Real.sqrt_div' _ hm0.le,
        Real.sqrt_mul hp0.le]
      have := Real.sqrt_pos.2 hp0
      have := Real.sqrt_pos.2 hm0
      field_simp
      rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hm0.le]
      ring_nf
      rw [Real.sq_sqrt hp0.le, Real.sq_sqrt hm0.le]
      ring
    have hZpos : 0 < ε0 + 2 * Real.sqrt (εp * εm) := by
      have : 0 ≤ ε0 := by
        rw [hε0, MRWeighted]
        refine Finset.sum_nonneg fun q _ => mul_nonneg ?_ (by split_ifs <;> norm_num)
        rw [ih' q]; exact div_nonneg (Real.exp_pos _).le hFpos.le
      have := Real.sqrt_pos.2 (mul_pos hp0 hm0)
      linarith
    -- new normalizer
    have hFnew : ∑ q, Real.exp (-MRDelta S y (MREnsemble S y h (t + 1)) q) =
        F * (ε0 + 2 * Real.sqrt (εp * εm)) := by
      rw [← hZ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hens, ih' q, neg_add, Real.exp_add]
      field_simp
    show D p * Real.exp (-((1 / 4) * Real.log (εp / εm)) * MRDelta S y (h t) p) /
        (ε0 + 2 * Real.sqrt (εp * εm)) = _
    rw [hFnew, hens, ih' p, neg_add, Real.exp_add, ← hα]
    field_simp
