-- Prove2me | solution 1 for RelaxedPRS.StrongCvx.eq_1_13
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-13T16:59:17.996997+00:00
-- url     : https://prove2.me/submissions/ac10be3f-bfa5-4e3e-80d6-fe9b0cfab20d

import Mathlib
import Definitions.hex_86.hex_46.Def_RelaxedPRS_StrongCvx_Setting

open scoped InnerProductSpace
open InnerProductSpace
open RelaxedPRS.StrongCvx

set_option maxHeartbeats 4000000

/-! ## Auxiliary `EReal` ↔ `ℝ` conversion lemmas -/

private theorem v28_le_sub_of_add_coe_le {a : EReal} {c r : ℝ} (ha : a ≠ ⊥)
    (h : a + (c : EReal) ≤ (r : EReal)) : a ≠ ⊤ ∧ a.toReal ≤ r - c := by
  have hatop : a ≠ ⊤ := by
    rintro rfl
    rw [EReal.top_add_coe] at h
    exact absurd h (not_le.mpr (EReal.coe_lt_top r))
  refine ⟨hatop, ?_⟩
  rw [← EReal.coe_toReal hatop ha, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith

private theorem v28_coe_le_toReal {a : EReal} {c : ℝ} (h : (c : EReal) ≤ a)
    (hatop : a ≠ ⊤) : c ≤ a.toReal := by
  have habot : a ≠ ⊥ := by
    rintro rfl
    exact absurd h (not_le.mpr (EReal.bot_lt_coe c))
  rw [← EReal.coe_toReal hatop habot, EReal.coe_le_coe_iff] at h
  exact h

theorem solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hf : ThreeOpSplitting.ConvexRates.IsProperClosedConvex f)
    (μ β : ℝ) (hμ : 0 ≤ μ) (hβ : 0 ≤ β)
    (hsc : IsStrongCvxE μ f) (hl : 0 < β → HasLipGrad β f)
    (x y u v : H)
    (hu : u ∈ MoreauProx.Characterization.subgrad f x)
    (hv : v ∈ MoreauProx.Characterization.subgrad f y) :
    f y + ((⟪x - y, v⟫_ℝ + auxS μ β x y u v : ℝ) : EReal) ≤ f x := by
  have hxbot : f x ≠ ⊥ := hu.1
  have hxtop : f x ≠ ⊤ := hu.2.1
  have hybot : f y ≠ ⊥ := hv.1
  have hytop : f y ≠ ⊤ := hv.2.1
  -- ### Part (A): the strong convexity bound with modulus `μ / 2`.
  have hA : f y + ((⟪x - y, v⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤ f x := by
    have hreal : (f y).toReal + ⟪x - y, v⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 ≤ (f x).toReal := by
      have fam : ∀ t : ℝ, 0 < t → t ≤ 1 →
          (f y).toReal + ⟪x - y, v⟫_ℝ + μ / 2 * (1 - t) * ‖x - y‖ ^ 2 ≤ (f x).toReal := by
        intro t ht0 ht1
        have hsc' := hsc x y t ht0.le ht1
        have hxcoe : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hxtop hxbot).symm
        have hycoe : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hytop hybot).symm
        have hx1 : (t : EReal) * f x = ((t * (f x).toReal : ℝ) : EReal) := by
          conv_lhs => rw [hxcoe]
          rw [EReal.coe_mul]
        have hy1 : ((1 - t : ℝ) : EReal) * f y
            = (((1 - t) * (f y).toReal : ℝ) : EReal) := by
          conv_lhs => rw [hycoe]
          rw [EReal.coe_mul]
        have hR : (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y
            = ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
          rw [hx1, hy1, ← EReal.coe_add]
        rw [hR] at hsc'
        let w : H := t • x + (1 - t) • y
        have hw : w = t • x + (1 - t) • y := rfl
        rw [← hw] at hsc'
        have hsg := hv.2.2 w
        have hwy : w - y = t • (x - y) := by
          rw [hw]
          module
        rw [hwy, real_inner_smul_left] at hsg
        have hsg' : (((f y).toReal + t * ⟪x - y, v⟫_ℝ : ℝ) : EReal) ≤ f w := by
          rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_add] at hsg
          exact hsg
        have hwbot : f w ≠ ⊥ := by
          intro hbot
          rw [hbot] at hsg'
          exact absurd hsg' (not_le.mpr (EReal.bot_lt_coe _))
        obtain ⟨hwtop, hwle⟩ := v28_le_sub_of_add_coe_le (a := f w)
          (c := μ / 2 * t * (1 - t) * ‖x - y‖ ^ 2)
          (r := t * (f x).toReal + (1 - t) * (f y).toReal) hwbot hsc'
        have hyle : (f y).toReal + t * ⟪x - y, v⟫_ℝ ≤ (f w).toReal :=
          v28_coe_le_toReal hsg' hwtop
        have hmid : t * (f y).toReal + t * ⟪x - y, v⟫_ℝ
            + μ / 2 * t * (1 - t) * ‖x - y‖ ^ 2 ≤ t * (f x).toReal := by
          have e1 : t * (f x).toReal + (1 - t) * (f y).toReal
              = t * (f x).toReal + (f y).toReal - t * (f y).toReal := by ring
          linarith [hwle, hyle, e1]
        have heq : t * ((f y).toReal + ⟪x - y, v⟫_ℝ + μ / 2 * (1 - t) * ‖x - y‖ ^ 2)
            = t * (f y).toReal + t * ⟪x - y, v⟫_ℝ
              + μ / 2 * t * (1 - t) * ‖x - y‖ ^ 2 := by
          ring
        by_contra hcon
        push_neg at hcon
        have hlt : t * (f x).toReal
            < t * ((f y).toReal + ⟪x - y, v⟫_ℝ + μ / 2 * (1 - t) * ‖x - y‖ ^ 2) :=
          mul_lt_mul_of_pos_left hcon ht0
        linarith [hlt, hmid, heq]
      refine le_of_forall_pos_le_add ?_
      intro ε hε
      have hCnn : 0 ≤ μ / 2 * ‖x - y‖ ^ 2 := by
        have h1 : (0 : ℝ) ≤ μ / 2 := by linarith
        exact mul_nonneg h1 (sq_nonneg _)
      set t : ℝ := min 1 (ε / (μ / 2 * ‖x - y‖ ^ 2 + 1)) with ht
      have ht0 : 0 < t := lt_min one_pos (div_pos hε (by linarith))
      have ht1 : t ≤ 1 := min_le_left _ _
      have hCt : μ / 2 * ‖x - y‖ ^ 2 * t ≤ ε := by
        have h1 : t ≤ ε / (μ / 2 * ‖x - y‖ ^ 2 + 1) := min_le_right _ _
        have h2 : (0 : ℝ) < μ / 2 * ‖x - y‖ ^ 2 + 1 := by linarith
        have h4 : μ / 2 * ‖x - y‖ ^ 2 * (ε / (μ / 2 * ‖x - y‖ ^ 2 + 1)) ≤ ε := by
          field_simp
          nlinarith [hCnn, hε.le]
        exact le_trans (mul_le_mul_of_nonneg_left h1 hCnn) h4
      have hfam := fam t ht0 ht1
      have he : μ / 2 * (1 - t) * ‖x - y‖ ^ 2
          = μ / 2 * ‖x - y‖ ^ 2 - μ / 2 * ‖x - y‖ ^ 2 * t := by ring
      linarith [hfam, hCt, he]
    rw [← EReal.coe_toReal hytop hybot, ← EReal.coe_toReal hxtop hxbot, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith
  -- ### Part (B): the gradient regularity bound with modulus `β / 2`.
  have hB : f y + ((⟪x - y, v⟫_ℝ + β / 2 * ‖u - v‖ ^ 2 : ℝ) : EReal) ≤ f x := by
    rcases eq_or_lt_of_le hβ with hβ0 | hβpos
    · -- `β = 0`: the quadratic term vanishes and (A) applies.
      have hmono : ((⟪x - y, v⟫_ℝ + β / 2 * ‖u - v‖ ^ 2 : ℝ) : EReal)
          ≤ ((⟪x - y, v⟫_ℝ + μ / 2 * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        have hβz : β = 0 := hβ0.symm
        subst hβz
        have h1 : (0 : ℝ) ≤ μ / 2 * ‖x - y‖ ^ 2 := by
          have h2 : (0 : ℝ) ≤ μ / 2 := by linarith
          exact mul_nonneg h2 (sq_nonneg _)
        nlinarith
      exact le_trans (add_le_add (le_refl (f y)) hmono) hA
    · -- `β > 0`: `f` is a real smooth convex function and `u`, `v` are its gradients.
      obtain ⟨hh, hfe, hconv, hdiff, hlip⟩ := hl hβpos
      have hvy : ∀ z : H, hh y + ⟪z - y, v⟫_ℝ ≤ hh z := by
        intro z
        have h := hv.2.2 z
        simp only [hfe] at h
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
        exact h
      have hux : ∀ z : H, hh x + ⟪z - x, u⟫_ℝ ≤ hh z := by
        intro z
        have h := hu.2.2 z
        simp only [hfe] at h
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
        exact h
      -- The first-order gradient inequality for the convex `hh`.
      have hgradineq : ∀ a b : H, hh a + inner ℝ (gradient hh a) (b - a) ≤ hh b := by
        intro a b
        have hconvline : ConvexOn ℝ Set.univ (fun t : ℝ => hh (a + t • (b - a))) := by
          refine ⟨convex_univ, ?_⟩
          intro s _ t _ lam mu hlam hmu hsum
          have hmu' : mu = 1 - lam := by linarith
          subst hmu'
          have h := hconv.2 (x := a + s • (b - a)) (Set.mem_univ _)
            (y := a + t • (b - a)) (Set.mem_univ _) hlam
            (show (0 : ℝ) ≤ 1 - lam by linarith) hsum
          simp only [smul_eq_mul]
          have harg : a + (lam * s + (1 - lam) * t) • (b - a)
              = lam • (a + s • (b - a)) + (1 - lam) • (a + t • (b - a)) := by
            module
          rw [harg]
          simpa [smul_eq_mul] using h
        have hderiv : HasDerivAt (fun t : ℝ => hh (a + t • (b - a)))
            (inner ℝ (gradient hh a) (b - a)) 0 := by
          have h1 : HasLineDerivAt ℝ hh (fderiv ℝ hh a (b - a)) a (b - a) :=
            (hdiff a).hasFDerivAt.hasLineDerivAt (b - a)
          simpa [HasLineDerivAt] using h1
        have hslope := hconvline.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ))
          (Set.mem_univ (1 : ℝ)) zero_lt_one hderiv
        have hslope1 : slope (fun t : ℝ => hh (a + t • (b - a))) 0 1 = hh b - hh a := by
          rw [slope_def_field]
          simp [add_sub_cancel]
        rw [hslope1] at hslope
        linarith
      -- The descent lemma for `hh`.
      have hdescent : ∀ x w : H,
          hh x ≤ hh w + inner ℝ (gradient hh w) (x - w) + 1 / (2 * β) * ‖x - w‖ ^ 2 := by
        intro x w
        set d : H := x - w with hd
        have hφderiv : ∀ t : ℝ,
            HasDerivAt (fun s : ℝ => hh (w + s • d)) (inner ℝ (gradient hh (w + t • d)) d) t := by
          intro t
          have hline : HasDerivAt (fun s : ℝ => w + s • d) d t := by
            simpa using ((hasDerivAt_id t).smul_const d).const_add w
          have hgd : HasFDerivAt hh (fderiv ℝ hh (w + t • d)) (w + t • d) :=
            (hdiff (w + t • d)).hasFDerivAt
          have hcomp := hgd.comp_hasDerivAt t hline
          have hfun : (hh ∘ fun s : ℝ => w + s • d) = fun s : ℝ => hh (w + s • d) := rfl
          rw [hfun] at hcomp
          simpa only [inner_gradient_left] using hcomp
        have hψderiv : ∀ t : ℝ,
            HasDerivAt (fun s : ℝ => hh (w + s • d) - s * inner ℝ (gradient hh w) d -
                (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2)
              (inner ℝ (gradient hh (w + t • d)) d - inner ℝ (gradient hh w) d -
                (1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t)) t := by
          intro t
          have h1 := hφderiv t
          have h2 : HasDerivAt (fun s : ℝ => s * inner ℝ (gradient hh w) d)
              (inner ℝ (gradient hh w) d) t := by
            simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradient hh w) d)
          have h3 : HasDerivAt (fun s : ℝ => (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2)
              ((1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t)) t := by
            have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
              simpa using hasDerivAt_pow 2 t
            simpa using hp.const_mul ((1 / (2 * β)) * ‖d‖ ^ 2)
          exact (h1.sub h2).sub h3
        have hcont : ContinuousOn
            (fun s : ℝ => hh (w + s • d) - s * inner ℝ (gradient hh w) d -
              (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2) (Set.Icc (0 : ℝ) 1) := by
          apply ContinuousOn.sub
          · apply ContinuousOn.sub
            · exact (hdiff.continuous.comp
                (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
            · exact (continuous_id.mul continuous_const).continuousOn
          · exact (continuous_const.mul (continuous_id.pow 2)).continuousOn
        have hanti : AntitoneOn
            (fun s : ℝ => hh (w + s • d) - s * inner ℝ (gradient hh w) d -
              (1 / (2 * β)) * ‖d‖ ^ 2 * s ^ 2) (Set.Icc (0 : ℝ) 1) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (D := Set.Icc (0 : ℝ) 1)
            (f' := fun t => inner ℝ (gradient hh (w + t • d)) d - inner ℝ (gradient hh w) d -
              (1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t)) (convex_Icc 0 1) hcont ?_ ?_
          · intro t _
            exact (hψderiv t).hasDerivWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            obtain ⟨ht0, -⟩ := ht
            have hstep : inner ℝ (gradient hh (w + t • d)) d - inner ℝ (gradient hh w) d
                ≤ 1 / β * t * ‖d‖ ^ 2 := by
              rw [← inner_sub_left]
              calc inner ℝ (gradient hh (w + t • d) - gradient hh w) d
                  ≤ ‖gradient hh (w + t • d) - gradient hh w‖ * ‖d‖ := real_inner_le_norm _ _
                _ ≤ (β⁻¹ * (t * ‖d‖)) * ‖d‖ := by
                    apply mul_le_mul_of_nonneg_right _ (norm_nonneg d)
                    have hnorm : ‖t • d‖ = t * ‖d‖ := by
                      rw [norm_smul, Real.norm_of_nonneg ht0.le]
                    simpa [hnorm] using hlip (w + t • d) w
                _ = 1 / β * t * ‖d‖ ^ 2 := by ring
            have hqval : (1 / (2 * β)) * ‖d‖ ^ 2 * (2 * t) = 1 / β * t * ‖d‖ ^ 2 := by
              field_simp
            linarith
        have h10 := hanti (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨le_refl 0, zero_le_one⟩)
          (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 from ⟨zero_le_one, le_refl 1⟩) zero_le_one
        have h10' : hh x - inner ℝ (gradient hh w) (x - w) - 1 / (2 * β) * ‖x - w‖ ^ 2
            ≤ hh w := by
          simpa [hd, add_sub_cancel] using h10
        linarith
      -- Subgradients of a differentiable convex function are its gradients.
      have hsub_eq_grad : ∀ (z w : H), (∀ t : H, hh z + ⟪t - z, w⟫_ℝ ≤ hh t) →
          w = gradient hh z := by
        intro z w hw
        have hkey : ∀ d : H, ⟪d, w - gradient hh z⟫_ℝ ≤ 0 := by
          intro d
          have hbdd : ∀ s : ℝ, 0 < s →
              ⟪d, w - gradient hh z⟫_ℝ ≤ (1 / (2 * β) * ‖d‖ ^ 2) * s := by
            intro s hs
            have h1 := hw (z + s • d)
            have h2 := hdescent (z + s • d) z
            have h3 : z + s • d - z = s • d := by abel
            rw [h3, real_inner_smul_left] at h1
            have h4 : ‖s • d‖ ^ 2 = s ^ 2 * ‖d‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg hs.le]
              ring
            rw [h3, h4, real_inner_smul_right] at h2
            have e1 : s * ⟪d, w - gradient hh z⟫_ℝ
                = s * ⟪d, w⟫_ℝ - s * ⟪d, gradient hh z⟫_ℝ := by
              rw [inner_sub_right]
              ring
            have e2 : s * ((1 / (2 * β) * ‖d‖ ^ 2) * s)
                = 1 / (2 * β) * (s ^ 2 * ‖d‖ ^ 2) := by ring
            have hcommd : s * ⟪gradient hh z, d⟫_ℝ = s * ⟪d, gradient hh z⟫_ℝ := by
              rw [real_inner_comm]
            have hmain : s * ⟪d, w - gradient hh z⟫_ℝ
                ≤ s * ((1 / (2 * β) * ‖d‖ ^ 2) * s) := by
              rw [e1, e2]
              linarith [h1, h2, hcommd]
            by_contra hcon
            push_neg at hcon
            have hlt : s * ((1 / (2 * β) * ‖d‖ ^ 2) * s)
                < s * ⟪d, w - gradient hh z⟫_ℝ := mul_lt_mul_of_pos_left hcon hs
            linarith
          refine le_of_forall_pos_le_add ?_
          intro ε hε
          have hK : (0 : ℝ) ≤ 1 / (2 * β) * ‖d‖ ^ 2 := by
            have h2β : (0 : ℝ) < 2 * β := by linarith
            exact mul_nonneg (le_of_lt (one_div_pos.mpr h2β)) (sq_nonneg _)
          set s : ℝ := min 1 (ε / (1 / (2 * β) * ‖d‖ ^ 2 + 1)) with hsdef
          have hs0 : 0 < s := lt_min one_pos (div_pos hε (by linarith))
          have hsle : s ≤ ε / (1 / (2 * β) * ‖d‖ ^ 2 + 1) := min_le_right _ _
          have hKs : (1 / (2 * β) * ‖d‖ ^ 2) * s ≤ ε := by
            have h2 : (0 : ℝ) < 1 / (2 * β) * ‖d‖ ^ 2 + 1 := by linarith
            have h4 : (1 / (2 * β) * ‖d‖ ^ 2) * (ε / (1 / (2 * β) * ‖d‖ ^ 2 + 1)) ≤ ε := by
              field_simp
              nlinarith [hK, hε.le]
            exact le_trans (mul_le_mul_of_nonneg_left hsle hK) h4
          linarith [hbdd s hs0, hKs]
        have hfin : ⟪w - gradient hh z, w - gradient hh z⟫_ℝ ≤ 0 :=
          hkey (w - gradient hh z)
        rw [real_inner_self_eq_norm_sq] at hfin
        have hnorm0 : ‖w - gradient hh z‖ = 0 := by
          nlinarith [hfin, norm_nonneg (w - gradient hh z)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      have hv_eq : v = gradient hh y := hsub_eq_grad y v hvy
      have hu_eq : u = gradient hh x := hsub_eq_grad x u hux
      have hsmooth : hh y + (⟪x - y, v⟫_ℝ + β / 2 * ‖u - v‖ ^ 2) ≤ hh x := by
        rw [hv_eq, hu_eq]
        set w0 : H := gradient hh x - gradient hh y with hw0
        have h1 := hdescent (x - β • w0) x
        have hzx : (x - β • w0) - x = -(β • w0) := by abel
        rw [hzx, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
          Real.norm_of_nonneg hβpos.le] at h1
        have hb2 : 1 / (2 * β) * (β * ‖w0‖) ^ 2 = β / 2 * ‖w0‖ ^ 2 := by
          have hβne : β ≠ 0 := ne_of_gt hβpos
          field_simp
        rw [hb2] at h1
        have h2 := hgradineq y (x - β • w0)
        have hzy : (x - β • w0) - y = (x - y) - β • w0 := by abel
        rw [hzy, inner_sub_right, real_inner_smul_right] at h2
        have hinner : ⟪gradient hh x, w0⟫_ℝ - ⟪gradient hh y, w0⟫_ℝ = ‖w0‖ ^ 2 := by
          rw [← inner_sub_left, ← hw0, real_inner_self_eq_norm_sq]
        have hinner2 : β * ⟪gradient hh x, w0⟫_ℝ - β * ⟪gradient hh y, w0⟫_ℝ
            = β * ‖w0‖ ^ 2 := by
          rw [← mul_sub, hinner]
        have hcomm2 : ⟪x - y, gradient hh y⟫_ℝ = ⟪gradient hh y, x - y⟫_ℝ :=
          real_inner_comm _ _
        nlinarith [h1, h2, hinner2, hcomm2]
      have hfin2 : f y + ((⟪x - y, v⟫_ℝ + β / 2 * ‖u - v‖ ^ 2 : ℝ) : EReal)
          = ((hh y + (⟪x - y, v⟫_ℝ + β / 2 * ‖u - v‖ ^ 2) : ℝ) : EReal) := by
        rw [hfe y, ← EReal.coe_add]
      rw [hfin2, hfe x, EReal.coe_le_coe_iff]
      exact hsmooth
  -- ### Combine both bounds through `max`.
  have hauxS : auxS μ β x y u v
      = max (μ / 2 * ‖x - y‖ ^ 2) (β / 2 * ‖u - v‖ ^ 2) := rfl
  rw [hauxS]
  rcases le_total (μ / 2 * ‖x - y‖ ^ 2) (β / 2 * ‖u - v‖ ^ 2) with hle | hle
  · rw [max_eq_right hle]
    exact hB
  · rw [max_eq_left hle]
    exact hA
