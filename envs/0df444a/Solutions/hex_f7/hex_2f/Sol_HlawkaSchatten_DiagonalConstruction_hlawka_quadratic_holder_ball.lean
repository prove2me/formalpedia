-- Prove2me | solution 1 for HlawkaSchatten.DiagonalConstruction.hlawka_quadratic_holder_ball
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T22:13:12.878124+00:00
-- url     : https://prove2.me/submissions/6be0bf18-d689-43bc-b884-0a1e2904db26

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

private lemma cap_mono {q w K L : ℝ} (hq : 1 ≤ q) (hw : 0 ≤ w) (hw' : w < 1 / 2)
    (hK : 1 ≤ K) (hKL : K ≤ L) :
    w * (1 / K) ^ q + (1 - w) * (2 - 1 / K) ^ q ≤
    w * (1 / L) ^ q + (1 - w) * (2 - 1 / L) ^ q := by
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < q := by linarith
  have ha : StrictAntiOn (fun u : ℝ => w * u ^ q + (1 - w) * (2 - u) ^ q) (Set.Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hq0.le)) |>.add
        (continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
          (fun _ => Or.inr hq0.le)))).continuousOn
    rw [interior_Icc]
    intro u hu
    have hu0 := hu.1
    have hu1 := hu.2
    have hd := (((hasDerivAt_id' u).rpow_const (Or.inr hq)).const_mul w).add
      ((((hasDerivAt_id' u).const_sub 2).rpow_const (Or.inr hq)).const_mul (1 - w))
    refine lt_of_eq_of_lt hd.deriv ?_
    have hb : 0 < 2 - u := by linarith
    have hm := Real.rpow_le_rpow hu0.le (show u ≤ 2 - u by linarith) (sub_nonneg.mpr hq)
    have hh := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hm
      (show w < 1 - w by linarith) hw (show 0 < (2 - u) ^ (q - 1) by positivity)
    nlinarith [mul_lt_mul_of_pos_left hh hq0]
  have hu : 1 / K ≤ 1 := (div_le_iff₀ hK0).mpr (by linarith)
  have hv := one_div_le_one_div_of_le hK0 hKL
  exact ha.antitoneOn ⟨by positivity, hv.trans hu⟩ ⟨by positivity, hu⟩ hv

-- Follow the segments from L to the four coordinates. Monotone secant
-- slopes of y ↦ y^(r-1) control the derivative by two moments.
private lemma ball_extreme {r L D : ℝ} (hr : 2 ≤ r) (hL : 0 ≤ L) (hD : 0 < D)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hlin : ∑ i, (w i - L) = D) (hsq : ∑ i, (w i - L)^2 ≤ D^2) :
    ∑ i, (w i)^r ≤ (L + D)^r + 3 * L^r := by
  let d := fun i => w i - L
  let F := fun a t : ℝ => (L + t * a)^r
  let G := fun a t : ℝ => a * r * (L + t * a)^(r - 1)
  have hfg (a t : ℝ) : HasDerivAt (F a) (G a t) t := by
    simpa [F, G] using (((hasDerivAt_id' t).mul_const a).const_add L).rpow_const
      (p := r) (.inr (by linarith))
  let f := fun t => F D t - ∑ i, F (d i) t
  let g := fun t => G D t - ∑ i, G (d i) t
  have hder (t : ℝ) : HasDerivAt f (g t) t :=
    (hfg D t).sub (HasDerivAt.fun_sum (A := fun i => F (d i))
      (A' := fun i => G (d i) t) (fun i _ => hfg (d i) t))
  have hinc : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht0 := ht.1
    have htop : L < L + t * D := lt_add_of_pos_right _ (mul_pos ht0 hD)
    let P := fun y : ℝ => y^(r-1)
    let s := slope P L (L + t * D)
    have hs : 0 ≤ s := by
      unfold s
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hL htop.le (by linarith)))
        (sub_nonneg.mpr htop.le)
    have hslope (a : ℝ) : slope P L (L + t*a) * (t*a) = P (L+t*a) - P L := by
      rw [slope_def_field, add_sub_cancel_left]
      by_cases ha : t*a = 0
      · simp [ha]
      · exact div_mul_cancel₀ _ ha
    have hG (i : Fin 4) : G (d i) t ≤ d i * (r * P L) + (d i)^2 * (r*t*s) := by
      by_cases hi : d i = 0
      · simp [G, hi]
      have hiD : d i ≤ D := by
        have h := (Finset.single_le_sum (f := fun j => (d j)^2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hsq
        nlinarith
      have hpos : 0 ≤ L + t * d i := by
        unfold d
        nlinarith [mul_nonneg ht0.le (hw i), mul_nonneg (sub_nonneg.mpr ht.2.le) hL]
      have hmono : slope P L (L + t*d i) ≤ s :=
        (convexOn_rpow (p := r-1) (by linarith)).slope_mono (show L ∈ Set.Ici 0 from hL)
          ⟨hpos, show L + t*d i ≠ L from by simpa using mul_ne_zero ht0.ne' hi⟩
          ⟨hL.trans htop.le, htop.ne'⟩ (by gcongr)
      calc
        G (d i) t = d i * (r * P L) + (d i)^2 * (r*t*slope P L (L+t*d i)) := by
          change d i * r * P (L+t*d i) = _
          linear_combination -d i * r * hslope (d i)
        _ ≤ _ := by have : 0 ≤ r := by linarith
                    gcongr
    change ∑ i, d i = D at hlin
    change ∑ i, (d i)^2 ≤ D^2 at hsq
    apply sub_nonneg.mpr
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hG i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hlin]
    have hr0 : 0 ≤ r := by linarith
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ r*t*s by positivity)) _).trans ?_
    apply le_of_eq
    change _ + D^2 * (r*t*slope P L (L+t*D)) = D * r * P (L+t*D)
    linear_combination D * r * hslope D
  have h := hinc (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [f, F, d] at h
  linarith

private lemma ball_walsh {q : ℝ} (hq : 1 < q) (hq2 : q < 2)
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin 3 → ℝ) :
    let c := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2, -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
    (∑ i, w i * |c i / 2|^q) ≤
      (∑ i, (w i)^(2/(2-q)))^(1-q/2) * ∑ j, |x j|^q := by
  intro c
  have hq0 : 0 < q := by linarith
  have hq' : 0 < 2 - q := by linarith
  have hconj : Real.HolderConjugate (2/(2-q)) (2/q) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(lt_div_iff₀ hq').mpr (by linarith), by rw [inv_div, inv_div]; ring⟩
  refine (Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := w) (g := fun i => |c i / 2|^q)
    hconj (fun i _ => hw i) (fun i _ => by positivity)).trans ?_
  have he (y : ℝ) : (|y|^q)^(2/q) = y^2 := by
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two, sq_abs]
  have hs : (∑ i, (|c i / 2|^q)^(2/q)) = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
    simp only [he, Fin.sum_univ_four]
    change ((x 0 + x 1 + x 2)/2)^2 + ((x 0 - x 1 - x 2)/2)^2 +
      ((-x 0 + x 1 - x 2)/2)^2 + ((-x 0 - x 1 + x 2)/2)^2 = _
    ring
  rw [hs, show 1/(2/(2-q)) = 1-q/2 by rw [one_div, inv_div]; ring,
    show 1/(2/q) = q/2 by rw [one_div, inv_div]]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Finset.sum_nonneg
    (fun i _ => Real.rpow_nonneg (hw i) _)) _)
  have hp : 0 ≤ q/2 := by linarith
  have hp' : q/2 ≤ 1 := by linarith
  have hb (y : ℝ) : (y^2 : ℝ)^(q/2) = |y|^q := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show 2 * (q/2) = q by ring]
  rw [Fin.sum_univ_three, ← hb, ← hb, ← hb]
  exact (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hp hp').trans
    (add_le_add_left (Real.rpow_add_le_add_rpow (sq_nonneg _) (sq_nonneg _) hp hp') _)

private lemma ball_at_K {p K δ : ℝ} (hp : 2 < p) (hK : 1 ≤ K)
    (hd : 0 < δ) (hd' : δ < 1 / (2 * Real.sqrt 3))
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hball : ∑ i, (w i - 1/4)^2 ≤ δ^2) :
    let q := p/(p-1)
    let r := 2/(2-q)
    let H := 1/4 + Real.sqrt 3/2 * δ
    let L := 1/4 - Real.sqrt 3/6 * δ
    3 * (H^r + 3*L^r)^(1-q/2) ≤ H * (1/K)^q + (1-H) * (2-1/K)^q →
    let α := (∑ i, (w i)^r)^(1-q/2)
    3 * α ≤ w 0 * (1/K)^q + (1-w 0) * (2-1/K)^q ∧
    ∀ x : Fin 3 → ℝ,
      let c := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2, -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
      (∑ i, w i * |c i / 2|^q) ≤ ∑ j, α * |x j|^q := by
  intro q r H L htest α
  have hp1 : 0 < p - 1 := by linarith
  have hq : 1 < q := (lt_div_iff₀ hp1).mpr (by linarith)
  have hq2 : q < 2 := (div_lt_iff₀ hp1).mpr (by linarith)
  have hr : 2 ≤ r := (le_div_iff₀ (by linarith : 0 < 2-q)).mpr (by linarith)
  refine ⟨?_, fun x => ?_⟩
  · have hL : 0 ≤ L := by
      unfold L
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)).mp hd']
    have hD : 0 < H - L := by
      unfold H L
      linarith [show 0 < Real.sqrt 3 * δ by positivity]
    have hlin : ∑ i, (w i - L) = H - L := by
      rw [Finset.sum_sub_distrib, hsum]
      simp [H, L]
      ring
    have hsq : ∑ i, (w i - L)^2 ≤ (H-L)^2 := by
      rw [Fin.sum_univ_four] at hsum hball ⊢
      unfold H L
      linear_combination hball + (Real.sqrt 3 * δ / 3) * hsum -
        (δ^2 / 3) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have hext := ball_extreme hr hL hD w hw hlin hsq
    rw [add_sub_cancel] at hext
    have hwH : w 0 ≤ H := by
      have h := (Finset.single_le_sum (f := fun j => (w j - L)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ 0)).trans hsq
      nlinarith
    have hK0 : 0 < K := by linarith
    have hm : (1/K)^q ≤ (2-1/K)^q := by
      have h : 1/K ≤ 1 := (div_le_iff₀ hK0).mpr (by linarith)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg
      (fun i _ => Real.rpow_nonneg (hw i) _)) hext (by linarith : 0 ≤ 1-q/2))
      (by norm_num : (0:ℝ) ≤ 3)).trans (htest.trans ?_)
    linarith [mul_nonneg (sub_nonneg.mpr hwH) (sub_nonneg.mpr hm)]
  · rw [← Finset.mul_sum]
    exact ball_walsh hq hq2 w hw x

theorem solution {p K δ : ℝ} (hp : 2 < p)
    (hK : 1 ≤ K) (hKp : K ≤ cyclicConstant p)
    (hd : 0 < δ) (hd' : δ < 1 / (2 * Real.sqrt 3))
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hball : ∑ i, (w i - 1/4)^2 ≤ δ^2) :
    let q := p/(p-1)
    let r := 2/(2-q)
    let H := 1/4 + Real.sqrt 3/2 * δ
    let L := 1/4 - Real.sqrt 3/6 * δ
    3 * (H^r + 3*L^r)^(1-q/2) ≤ H * (1/K)^q + (1-H) * (2-1/K)^q →
    let α := (∑ i, (w i)^r)^(1-q/2)
    0 ≤ α ∧
    3 * α ≤ w 0 * (1 / cyclicConstant p)^q + (1-w 0) * (2 - 1 / cyclicConstant p)^q ∧
    ∀ x : Fin 3 → ℝ,
      let c := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2, -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
      (∑ i, w i * |c i / 2|^q) ≤ ∑ j, α * |x j|^q := by
  intro q r H L htest α
  have hq : 1 ≤ q := (le_div_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  have hH : H < 1/2 := by
    unfold H
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt 3)).mp hd']
  refine ⟨Real.rpow_nonneg (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hw i) r)) _, ?_⟩
  exact ball_at_K hp (hK.trans hKp) hd hd' w hw hsum hball
    (htest.trans (cap_mono hq (by unfold H; positivity) hH hK hKp))