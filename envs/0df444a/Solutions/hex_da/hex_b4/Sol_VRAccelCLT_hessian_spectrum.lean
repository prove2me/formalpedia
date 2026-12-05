-- Prove2me | solution 1 for VRAccelCLT.hessian_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T15:34:36.622963+00:00
-- url     : https://prove2.me/submissions/41c9d8a3-a733-49ca-b5aa-fcf21ef333b8

import Mathlib
import Definitions.hex_20.hex_3b.Def_VRAccelCLT_SmoothStronglyConvex
import Definitions.hex_2a.hex_9e.Def_VRAccelCLT_Assumption2i

open VRAccelCLT

private lemma hasDerivAt_comp_line {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcd : ContDiff ℝ 1 f) (x₀ u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x₀ + t • u)) (inner ℝ (gradient f (x₀ + s • u)) u) s := by
  have hdiff : Differentiable ℝ f := hcd.differentiable (by norm_num)
  have hf : HasFDerivAt f (fderiv ℝ f (x₀ + s • u)) (x₀ + s • u) :=
    (hdiff (x₀ + s • u)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x₀ + t • u) u s := by
    have h1 : HasDerivAt (fun t : ℝ => t • u) ((1 : ℝ) • u) s :=
      (hasDerivAt_id s).smul_const u
    simpa [one_smul] using h1.const_add x₀
  have hcomp : HasDerivAt (fun t : ℝ => f (x₀ + t • u)) ((fderiv ℝ f (x₀ + s • u)) u) s :=
    hf.comp_hasDerivAt s hline
  have hgrad : (fderiv ℝ f (x₀ + s • u)) u = inner ℝ (gradient f (x₀ + s • u)) u := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rwa [hgrad] at hcomp

private lemma symm_inner_of_assumption2i {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {RD : ℝ} {xstar : EuclideanSpace ℝ (Fin m)} {H : Matrix (Fin m) (Fin m) ℝ}
    (hcd : ContDiff ℝ 1 f) (hA2 : Assumption2i f xstar H RD)
    (u v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (Matrix.toEuclideanLin H v) u = inner ℝ (Matrix.toEuclideanLin H u) v := by
  rcases hA2 with ⟨hRD, hrem⟩
  have hdiff_bound : ∀ a b : EuclideanSpace ℝ (Fin m), ∀ t : ℝ, 0 < t →
      |f (xstar + t • a + t • b) - f (xstar + t • a) - f (xstar + t • b) + f xstar
        - t ^ 2 * inner ℝ (Matrix.toEuclideanLin H b) a| ≤
      RD * ((‖a‖ + ‖b‖) ^ 2 + ‖a‖ ^ 2) * ‖a‖ * t ^ 3 := by
    intro a b t ht
    let g : ℝ → ℝ := fun s => f (xstar + s • a + t • b) - f (xstar + s • a)
    let g' : ℝ → ℝ := fun s =>
      inner ℝ (gradient f (xstar + s • a + t • b) - gradient f (xstar + s • a)) a
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ => f ((xstar + t • b) + r • a))
          (inner ℝ (gradient f ((xstar + t • b) + s • a)) a) s :=
        hasDerivAt_comp_line hcd (xstar + t • b) a s
      have h1' : HasDerivAt (fun r : ℝ => f (xstar + r • a + t • b))
          (inner ℝ (gradient f (xstar + s • a + t • b)) a) s := by
        have heq : (fun r : ℝ => f ((xstar + t • b) + r • a)) =
            (fun r : ℝ => f (xstar + r • a + t • b)) := by
          ext r; congr 1; abel
        rw [heq] at h1
        convert h1 using 1
        congr 2; abel
      have h2 : HasDerivAt (fun r : ℝ => f (xstar + r • a))
          (inner ℝ (gradient f (xstar + s • a)) a) s :=
        hasDerivAt_comp_line hcd xstar a s
      have h3 := h1'.sub h2
      rw [← inner_sub_left] at h3
      exact h3
    have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
      (continuous_iff_continuousAt.mpr fun s => (hg_deriv s).continuousAt).continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht hg_cont
      (fun s _ => hg_deriv s)
    have hgt : g t - g 0 =
        f (xstar + t • a + t • b) - f (xstar + t • a) - f (xstar + t • b) + f xstar := by
      simp [g]; ring
    have hdelta : f (xstar + t • a + t • b) - f (xstar + t • a) - f (xstar + t • b) + f xstar =
        t * g' c := by
      rw [← hgt]
      have hne : t ≠ 0 := ne_of_gt ht
      field_simp [hne] at hslope
      linarith
    rw [hdelta]
    have hlin : Matrix.toEuclideanLin H (c • a + t • b) - Matrix.toEuclideanLin H (c • a) =
        t • Matrix.toEuclideanLin H b := by
      rw [map_add, add_sub_cancel_left, map_smul]
    have hsub : g' c - t * inner ℝ (Matrix.toEuclideanLin H b) a =
        inner ℝ ((gradient f (xstar + c • a + t • b) - Matrix.toEuclideanLin H (c • a + t • b)) -
          (gradient f (xstar + c • a) - Matrix.toEuclideanLin H (c • a))) a := by
      simp only [g']
      rw [← real_inner_smul_left, ← hlin]
      rw [← inner_sub_left]
      congr 1
      abel
    have hfactor : t * g' c - t ^ 2 * inner ℝ (Matrix.toEuclideanLin H b) a =
        t * (g' c - t * inner ℝ (Matrix.toEuclideanLin H b) a) := by ring
    rw [hfactor, abs_mul, abs_of_pos ht, hsub]
    have hcs : |inner ℝ ((gradient f (xstar + c • a + t • b) -
          Matrix.toEuclideanLin H (c • a + t • b)) -
          (gradient f (xstar + c • a) - Matrix.toEuclideanLin H (c • a))) a| ≤
        ‖(gradient f (xstar + c • a + t • b) - Matrix.toEuclideanLin H (c • a + t • b)) -
          (gradient f (xstar + c • a) - Matrix.toEuclideanLin H (c • a))‖ * ‖a‖ :=
      abs_real_inner_le_norm _ _
    have hrem1 : ‖gradient f (xstar + c • a + t • b) -
        Matrix.toEuclideanLin H (c • a + t • b)‖ ≤ RD * ‖c • a + t • b‖ ^ 2 := by
      have h := hrem (xstar + c • a + t • b)
      have heq : xstar + c • a + t • b - xstar = c • a + t • b := by abel
      rwa [heq] at h
    have hrem2 : ‖gradient f (xstar + c • a) -
        Matrix.toEuclideanLin H (c • a)‖ ≤ RD * ‖c • a‖ ^ 2 := by
      have h := hrem (xstar + c • a)
      have heq : xstar + c • a - xstar = c • a := by abel
      rwa [heq] at h
    have hc0 : 0 ≤ c := le_of_lt hc.1
    have hct : c ≤ t := le_of_lt hc.2
    have hn1 : ‖c • a + t • b‖ ≤ t * (‖a‖ + ‖b‖) := by
      calc ‖c • a + t • b‖ ≤ ‖c • a‖ + ‖t • b‖ := norm_add_le _ _
        _ = |c| * ‖a‖ + |t| * ‖b‖ := by simp [norm_smul]
        _ = c * ‖a‖ + t * ‖b‖ := by rw [abs_of_nonneg hc0, abs_of_pos ht]
        _ ≤ t * ‖a‖ + t * ‖b‖ := by gcongr
        _ = t * (‖a‖ + ‖b‖) := by ring
    have hn2 : ‖c • a‖ ≤ t * ‖a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      gcongr
    have hsq1 : ‖c • a + t • b‖ ^ 2 ≤ (t * (‖a‖ + ‖b‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hsq2 : ‖c • a‖ ^ 2 ≤ (t * ‖a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn2 2
    have htri : ‖(gradient f (xstar + c • a + t • b) - Matrix.toEuclideanLin H (c • a + t • b)) -
          (gradient f (xstar + c • a) - Matrix.toEuclideanLin H (c • a))‖ ≤
        RD * ((‖a‖ + ‖b‖) ^ 2 + ‖a‖ ^ 2) * t ^ 2 := by
      calc ‖(gradient f (xstar + c • a + t • b) - Matrix.toEuclideanLin H (c • a + t • b)) -
              (gradient f (xstar + c • a) - Matrix.toEuclideanLin H (c • a))‖
          ≤ ‖gradient f (xstar + c • a + t • b) - Matrix.toEuclideanLin H (c • a + t • b)‖ +
              ‖gradient f (xstar + c • a) - Matrix.toEuclideanLin H (c • a)‖ :=
            norm_sub_le _ _
        _ ≤ RD * ‖c • a + t • b‖ ^ 2 + RD * ‖c • a‖ ^ 2 := add_le_add hrem1 hrem2
        _ ≤ RD * (t * (‖a‖ + ‖b‖)) ^ 2 + RD * (t * ‖a‖) ^ 2 := by
            gcongr
        _ = RD * ((‖a‖ + ‖b‖) ^ 2 + ‖a‖ ^ 2) * t ^ 2 := by ring
    calc t * |inner ℝ ((gradient f (xstar + c • a + t • b) -
              Matrix.toEuclideanLin H (c • a + t • b)) -
              (gradient f (xstar + c • a) - Matrix.toEuclideanLin H (c • a))) a|
        ≤ t * (RD * ((‖a‖ + ‖b‖) ^ 2 + ‖a‖ ^ 2) * t ^ 2 * ‖a‖) := by
          gcongr
          exact le_trans hcs (mul_le_mul_of_nonneg_right htri (norm_nonneg a))
      _ = RD * ((‖a‖ + ‖b‖) ^ 2 + ‖a‖ ^ 2) * ‖a‖ * t ^ 3 := by ring
  let C : ℝ := RD * ((‖u‖ + ‖v‖) ^ 2 + ‖u‖ ^ 2) * ‖u‖ + RD * ((‖v‖ + ‖u‖) ^ 2 + ‖v‖ ^ 2) * ‖v‖
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ t : ℝ, 0 < t →
      |inner ℝ (Matrix.toEuclideanLin H v) u - inner ℝ (Matrix.toEuclideanLin H u) v| ≤ C * t := by
    intro t ht
    have h1 := hdiff_bound u v t ht
    have h2 := hdiff_bound v u t ht
    have hcomm : f (xstar + t • v + t • u) - f (xstar + t • v) - f (xstar + t • u) + f xstar =
        f (xstar + t • u + t • v) - f (xstar + t • u) - f (xstar + t • v) + f xstar := by
      have heq : xstar + t • v + t • u = xstar + t • u + t • v := by abel
      rw [heq]; ring
    rw [hcomm] at h2
    have htri : t ^ 2 * |inner ℝ (Matrix.toEuclideanLin H v) u -
        inner ℝ (Matrix.toEuclideanLin H u) v| ≤ C * t ^ 3 := by
      rw [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul]
      have hid : t ^ 2 * (inner ℝ (Matrix.toEuclideanLin H v) u -
          inner ℝ (Matrix.toEuclideanLin H u) v) =
          (f (xstar + t • u + t • v) - f (xstar + t • u) - f (xstar + t • v) + f xstar
            - t ^ 2 * inner ℝ (Matrix.toEuclideanLin H u) v) -
          (f (xstar + t • u + t • v) - f (xstar + t • u) - f (xstar + t • v) + f xstar
            - t ^ 2 * inner ℝ (Matrix.toEuclideanLin H v) u) := by ring
      rw [hid]
      calc |_ - _| ≤ |_| + |_| := abs_sub _ _
        _ ≤ RD * ((‖v‖ + ‖u‖) ^ 2 + ‖v‖ ^ 2) * ‖v‖ * t ^ 3 +
            RD * ((‖u‖ + ‖v‖) ^ 2 + ‖u‖ ^ 2) * ‖u‖ * t ^ 3 := add_le_add h2 h1
        _ = C * t ^ 3 := by dsimp [C]; ring
    have hsq : 0 < t ^ 2 := sq_pos_of_pos ht
    have htri' : t ^ 2 * |inner ℝ (Matrix.toEuclideanLin H v) u -
        inner ℝ (Matrix.toEuclideanLin H u) v| ≤ t ^ 2 * (C * t) := by
      linarith [show C * t ^ 3 = t ^ 2 * (C * t) by ring]
    exact le_of_mul_le_mul_left htri' hsq
  by_contra hne
  have hpos : 0 < |inner ℝ (Matrix.toEuclideanLin H v) u - inner ℝ (Matrix.toEuclideanLin H u) v| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  let t : ℝ := |inner ℝ (Matrix.toEuclideanLin H v) u - inner ℝ (Matrix.toEuclideanLin H u) v| /
      (2 * (C + 1))
  have ht : 0 < t := div_pos hpos (by linarith)
  have hle := hbound t ht
  have hlt : C * t < |inner ℝ (Matrix.toEuclideanLin H v) u -
      inner ℝ (Matrix.toEuclideanLin H u) v| := by
    dsimp [t]
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1))]
    nlinarith
  linarith

theorem solution {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (L η RD : ℝ)
    (xstar : EuclideanSpace ℝ (Fin m)) (H : Matrix (Fin m) (Fin m) ℝ)
    (hA1 : SmoothStronglyConvex f L η) (hmin : ∀ z, f xstar ≤ f z)
    (hA2 : Assumption2i f xstar H RD) :
    ∃ hH : H.IsHermitian, ∀ i, η ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ L := by
  rcases hA1 with ⟨hcd, hL, hlip, hη, hsc⟩
  have hsymm := symm_inner_of_assumption2i hcd hA2
  have hH : H.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have h := hsymm (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hval : ∀ p q : Fin m,
        inner ℝ (Matrix.toEuclideanLin H (EuclideanSpace.single q (1 : ℝ)))
          (EuclideanSpace.single p (1 : ℝ)) = H p q := by
      intro p q
      rw [PiLp.inner_apply]
      simp [Matrix.toLpLin_apply]
    rw [hval i j, hval j i] at h
    exact h.symm
  refine ⟨hH, fun i => ?_⟩
  rcases hA2 with ⟨hRD, hrem⟩
  have hgstar : gradient f xstar = 0 := by
    have h0 := hrem xstar
    simp only [sub_self, map_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  let v : EuclideanSpace ℝ (Fin m) := hH.eigenvectorBasis i
  let lam : ℝ := hH.eigenvalues i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hv_eig : Matrix.toEuclideanLin H v = lam • v := by
    apply WithLp.ofLp_injective
    have hm := hH.mulVec_eigenvectorBasis i
    simpa [v, lam, Matrix.toLpLin_apply] using hm
  have hrem_t : ∀ t : ℝ, 0 < t →
      ‖gradient f (xstar + t • v) - (t * lam) • v‖ ≤ RD * t ^ 2 := by
    intro t ht
    have h := hrem (xstar + t • v)
    have heq : xstar + t • v - xstar = t • v := by abel
    rw [heq, map_smul, hv_eig, smul_smul, norm_smul, hv_norm, mul_one,
      Real.norm_eq_abs, abs_of_pos ht] at h
    exact h
  constructor
  · -- Lower bound: η ≤ lam
    have hle : ∀ t : ℝ, 0 < t → η ≤ lam + RD * t := by
      intro t ht
      have hsc_t := hsc (xstar + t • v) xstar
      have heq : xstar + t • v - xstar = t • v := by abel
      rw [heq, hgstar, sub_zero, norm_smul, hv_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos ht] at hsc_t
      have hinner_eq : inner ℝ (gradient f (xstar + t • v)) (t • v) =
          t ^ 2 * lam + t * inner ℝ (gradient f (xstar + t • v) - (t * lam) • v) v := by
        have h1 : inner ℝ (gradient f (xstar + t • v)) (t • v) =
            t * inner ℝ (gradient f (xstar + t • v)) v := by
          rw [inner_smul_right]
        have h2 : inner ℝ (gradient f (xstar + t • v)) v =
            inner ℝ ((t * lam) • v) v +
              inner ℝ (gradient f (xstar + t • v) - (t * lam) • v) v := by
          rw [← inner_add_left]; simp
        have h3 : inner ℝ ((t * lam) • v) v = t * lam := by
          rw [inner_smul_left, real_inner_self_eq_norm_sq, hv_norm]; simp
        rw [h1, h2, h3]; ring
      have herr : inner ℝ (gradient f (xstar + t • v) - (t * lam) • v) v ≤ RD * t ^ 2 := by
        calc inner ℝ (gradient f (xstar + t • v) - (t * lam) • v) v
            ≤ |inner ℝ (gradient f (xstar + t • v) - (t * lam) • v) v| := le_abs_self _
          _ ≤ ‖gradient f (xstar + t • v) - (t * lam) • v‖ * ‖v‖ := abs_real_inner_le_norm _ _
          _ = ‖gradient f (xstar + t • v) - (t * lam) • v‖ := by rw [hv_norm, mul_one]
          _ ≤ RD * t ^ 2 := hrem_t t ht
      have hcomb : η * t ^ 2 ≤ t ^ 2 * lam + t * (RD * t ^ 2) := by
        rw [hinner_eq] at hsc_t
        have := mul_le_mul_of_nonneg_left herr (le_of_lt ht)
        linarith
      have hcomb' : t ^ 2 * η ≤ t ^ 2 * (lam + RD * t) := by linarith
      exact le_of_mul_le_mul_left hcomb' (sq_pos_of_pos ht)
    by_contra hlt
    push Not at hlt
    have h := hle ((η - lam) / (2 * RD)) (div_pos (by linarith) (by positivity))
    have hsimp : lam + RD * ((η - lam) / (2 * RD)) = (η + lam) / 2 := by
      field_simp [ne_of_gt hRD]; ring
    linarith
  · -- Upper bound: lam ≤ L
    have hle : ∀ t : ℝ, 0 < t → lam ≤ L + RD * t := by
      intro t ht
      have hlip_t := hlip (xstar + t • v) xstar
      have heq : xstar + t • v - xstar = t • v := by abel
      rw [heq, hgstar, sub_zero, norm_smul, hv_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos ht] at hlip_t
      have hnorm : ‖(t * lam) • v‖ ≤ ‖gradient f (xstar + t • v)‖ +
          ‖gradient f (xstar + t • v) - (t * lam) • v‖ := by
        have htri := norm_sub_le (gradient f (xstar + t • v))
          (gradient f (xstar + t • v) - (t * lam) • v)
        simpa using htri
      rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos ht] at hnorm
      have hcomb : t * lam ≤ t * (L + RD * t) := by
        have h1 : t * lam ≤ t * |lam| :=
          mul_le_mul_of_nonneg_left (le_abs_self lam) (le_of_lt ht)
        have h2 := hrem_t t ht
        linarith
      exact le_of_mul_le_mul_left hcomb ht
    by_contra hlt
    push Not at hlt
    have h := hle ((lam - L) / (2 * RD)) (div_pos (by linarith) (by positivity))
    have hsimp : L + RD * ((lam - L) / (2 * RD)) = (lam + L) / 2 := by
      field_simp [ne_of_gt hRD]; ring
    linarith
