-- Prove2me | solution 1 for SpatialDemandEq.Optimal.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:03.486072+00:00
-- url     : https://prove2.me/submissions/9bc8f83c-09e7-4ae1-a921-caffc5e39c20

import Mathlib
import Definitions.hex_a6.hex_6e.Def_SpatialDemandEq_Optimal_Model

open MeasureTheory SpatialDemandEq.Optimal

open SpatialDemandEq
open SpatialDemandEq.Optimal

theorem solution {n K : ℕ} (S : Set (E n)) (ν : Measure (E n)) (dst : E n → E n → ℝ)
    (xs : Fin K → E n) (c lam : ℝ) (hS : Standing S ν dst xs c lam) (μ : Fin K → ℝ) :
    (∀ (wl : ℝ → Fin K → ℝ) (wl' : Fin K → ℝ),
        (∀ᶠ l in nhds lam, IsEqWeight ν S (distFn dst xs) c l μ (wl l)) →
        HasDerivAt wl wl' lam →
        (∀ j, DifferentiableAt ℝ
          (fun w : Fin K → ℝ => area ν (cell S (distFn dst xs) w j)) (wl lam)) →
        ∀ j, 0 ≤ wl' j) ∧
    (∀ (k : Fin K) (wm : ℝ → Fin K → ℝ) (wm' : Fin K → ℝ),
        (∀ᶠ t in nhds (μ k),
          IsEqWeight ν S (distFn dst xs) c lam (Function.update μ k t) (wm t)) →
        HasDerivAt wm wm' (μ k) →
        (∀ j, DifferentiableAt ℝ
          (fun w : Fin K → ℝ => area ν (cell S (distFn dst xs) w j)) (wm (μ k))) →
        (∀ j, wm' j ≤ 0) ∧ ∀ j, j ≠ k → wm' k < wm' j) := by
          classical
          letI : IsProbabilityMeasure ν := hS.prob
          letI : Nonempty (Fin K) := ⟨⟨0, hS.K_pos⟩⟩
          let A : (Fin K → ℝ) → Fin K → ℝ := fun w j =>
            area ν (cell S (distFn dst xs) w j)
          let D : (Fin K → ℝ) → (Fin K → ℝ) → Fin K → ℝ := fun w v j =>
            fderiv ℝ (fun z => A z j) w v
          have hAnonneg (w : Fin K → ℝ) (j : Fin K) : 0 ≤ A w j :=
            ENNReal.toReal_nonneg
          have hmin (w v : Fin K → ℝ) (j : Fin K)
              (hj : ∀ i, v j ≤ v i)
              (hA : DifferentiableAt ℝ (fun z => A z j) w) : 0 ≤ D w v j := by
            let r : ℝ → Fin K → ℝ := fun t => w + t • v
            have hr : HasDerivAt r v 0 := by
              simpa [r] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w)
            have hmono : Monotone (fun t => A (r t) j) := by
              intro a b hab
              apply ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono ?_)
              intro x hx
              refine ⟨hx.1, ?_⟩
              intro i hi
              have hx' := hx.2 i hi
              have hmul := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (hj i))
              change distFn dst xs j x + (w j + b * v j) ≤
                distFn dst xs i x + (w i + b * v i)
              change distFn dst xs j x + (w j + a * v j) ≤
                distFn dst xs i x + (w i + a * v i) at hx'
              nlinarith
            have hd : HasDerivAt (fun t => A (r t) j) (D w v j) 0 := by
              simpa [r, D, Function.comp_def] using! hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hr (by simp [r])
            simpa [hd.deriv] using hmono.deriv_nonneg (x := 0)
          have hmax (w v : Fin K → ℝ) (j : Fin K)
              (hj : ∀ i, v i ≤ v j)
              (hA : DifferentiableAt ℝ (fun z => A z j) w) : D w v j ≤ 0 := by
            have hh := hmin w (-v) j (fun i => by simpa using neg_le_neg (hj i)) hA
            simpa [D] using hh
          have hpos (l : ℝ) (m w : Fin K → ℝ)
              (he : IsEqWeight ν S (distFn dst xs) c l m w) (j : Fin K) :
              0 < m j - l * A w j ∧ 0 < w j := by
            have hg : 0 < m j - l * A w j := sub_pos.mpr (he j).1
            exact ⟨hg, (he j).2 ▸ div_pos hS.c_pos hg⟩
          have hdiff (x : ℝ) (L : ℝ → ℝ) (L' : ℝ)
              (M : ℝ → Fin K → ℝ) (M' : Fin K → ℝ)
              (w : ℝ → Fin K → ℝ) (v : Fin K → ℝ)
              (he : ∀ᶠ t in nhds x, IsEqWeight ν S (distFn dst xs) c (L t) (M t) (w t))
              (hL : HasDerivAt L L' x) (hM : HasDerivAt M M' x)
              (hw : HasDerivAt w v x)
              (hA : ∀ j, DifferentiableAt ℝ (fun z => A z j) (w x)) (j : Fin K) :
              v j * (M x j - L x * A (w x) j) +
                w x j * (M' j - (L' * A (w x) j + L x * D (w x) v j)) = 0 := by
            have hdA : HasDerivAt (fun t => A (w t) j) (D (w x) v j) x :=
              (hA j).hasFDerivAt.comp_hasDerivAt x hw
            have hd := (hasDerivAt_pi.mp hw j).mul
              ((hasDerivAt_pi.mp hM j).sub (hL.mul hdA))
            have heq : (fun t => w t j * (M t j - L t * A (w t) j)) =ᶠ[nhds x]
                (fun _ => c) := by
              filter_upwards [he] with t ht
              rw [(ht j).2]
              exact div_mul_cancel₀ c (ne_of_gt (sub_pos.mpr (ht j).1))
            exact hd.unique ((hasDerivAt_const x c).congr_of_eventuallyEq heq)
          constructor
          · intro w v he hw hA
            have hb := he.self_of_nhds
            have hd (j : Fin K) := hdiff lam (fun t => t) 1 (fun _ => μ) 0 w v he
              (hasDerivAt_id lam) (hasDerivAt_const lam μ) hw hA j
            obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
            have hmini : ∀ j, v i ≤ v j := fun j => hi j (Finset.mem_univ j)
            have ha := hmin (w lam) v i hmini (hA i)
            have hp := hpos lam μ (w lam) hb i
            have hn : 0 ≤ A (w lam) i + lam * D (w lam) v i :=
              add_nonneg (hAnonneg _ _) (mul_nonneg hS.lam_pos.le ha)
            have hv : 0 ≤ v i := by
              have heqi := hd i
              simp only [Pi.zero_apply, one_mul] at heqi
              nlinarith [mul_nonneg hp.2.le hn]
            intro j
            exact hv.trans (hmini j)
          · intro k w v he hw hA
            let e : Fin K → ℝ := fun j => if j = k then 1 else 0
            have hM : HasDerivAt (fun t : ℝ => Function.update μ k t) e (μ k) := by
              apply hasDerivAt_pi.mpr
              intro j
              by_cases hj : j = k
              · subst j
                simpa [e] using! hasDerivAt_id (μ k)
              · simpa [e, hj] using hasDerivAt_const (μ k) (μ j)
            have hb : IsEqWeight ν S (distFn dst xs) c lam μ (w (μ k)) := by
              simpa using he.self_of_nhds
            have hd (j : Fin K) : v j * (μ j - lam * A (w (μ k)) j) +
                w (μ k) j * (e j - lam * D (w (μ k)) v j) = 0 := by
              simpa using hdiff (μ k) (fun _ => lam) 0 (fun t => Function.update μ k t)
                e w v he (hasDerivAt_const (μ k) lam) hM hw hA j
            have hnonpos : ∀ j, v j ≤ 0 := by
              obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
              have hmaxi : ∀ j, v j ≤ v i := fun j => hi j (Finset.mem_univ j)
              have ha := hmax (w (μ k)) v i hmaxi (hA i)
              have hp := hpos lam μ (w (μ k)) hb i
              have he_nonneg : 0 ≤ e i := by simp [e]; split_ifs <;> norm_num
              have hn : 0 ≤ e i - lam * D (w (μ k)) v i := by
                nlinarith [mul_nonpos_of_nonneg_of_nonpos hS.lam_pos.le ha]
              have hv : v i ≤ 0 := by
                have heqi := hd i
                nlinarith [mul_nonneg hp.2.le hn]
              exact fun j => (hmaxi j).trans hv
            have hnotzero : v ≠ 0 := by
              intro hv
              have hk := hd k
              have hp := (hpos lam μ (w (μ k)) hb k).2
              simp [hv, D, e] at hk
              linarith
            have hminneg (j : Fin K) (hj : ∀ i, v j ≤ v i) : v j < 0 := by
              refine lt_of_le_of_ne (hnonpos j) ?_
              intro hz
              apply hnotzero
              ext i
              exact le_antisymm (hnonpos i) (by simpa [hz] using hj i)
            have hminisk (j : Fin K) (hj : ∀ i, v j ≤ v i) : j = k := by
              by_contra hjk
              have ha := hmin (w (μ k)) v j hj (hA j)
              have hp := hpos lam μ (w (μ k)) hb j
              have hn : 0 ≤ lam * D (w (μ k)) v j := mul_nonneg hS.lam_pos.le ha
              have heqj := hd j
              simp only [e, if_neg hjk, zero_sub] at heqj
              have hv := hminneg j hj
              nlinarith [mul_nonneg hp.2.le hn]
            obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
            have hmini : ∀ j, v i ≤ v j := fun j => hi j (Finset.mem_univ j)
            have hik := hminisk i hmini
            subst i
            refine ⟨hnonpos, ?_⟩
            intro j hj
            apply lt_of_le_of_ne (hmini j)
            intro heq
            have hjmin : ∀ i, v j ≤ v i := by intro i; rw [← heq]; exact hmini i
            exact hj (hminisk j hjmin)
