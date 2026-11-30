-- Prove2me | solution 1 for LargeCongestion.Poisson.Supplement.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:15:17.669113+00:00
-- url     : https://prove2.me/submissions/e35fe481-3a14-42d3-a712-fb58d191fa7a

import Mathlib
import Definitions.hex_e0.hex_fb.Def_LargeCongestion_Poisson_Supplement_Approximation
import Definitions.hex_f8.hex_85.Def_LargeCongestion_Poisson_Supplement_Norms

open LargeCongestion
open LargeCongestion.Poisson
open LargeCongestion.Poisson.Supplement

theorem solution {E T : Type*} [Fintype E] [DecidableEq E] [Fintype T] [DecidableEq T]
    (S : T → Finset (Finset E)) (C D : E → ℝ → ℝ)
    (hS : StrategiesNonempty S) (hC : ContinuousCosts C)
    (d : T → ℝ) (yhat : T → Finset E → ℝ) (xhat : E → ℝ)
    (heq : IsWardrop S C d yhat xhat) (dmax cmin B : ℝ)
    (hd : ∑ t, d t ≤ dmax) (hcmin : 0 < cmin)
    (hderiv : HasCostDerivative C D dmax)
    (hlower : ∀ e x, x ∈ Set.Icc 0 dmax → cmin ≤ D e x)
    (hB : ∀ t, ∀ s ∈ S t, ∑ e ∈ s, C e dmax ≤ B) :
    (∀ (ε : ℝ) (y : T → Finset E → ℝ) (x : E → ℝ), IsEpsWardrop S C d ε y x →
      loadNorm (fun e => x e - xhat e) ≤ Real.sqrt (ε * dmax / cmin)) ∧
    (∀ (d' : T → ℝ) (y' : T → Finset E → ℝ) (x' : E → ℝ),
      IsWardrop S C d' y' x' → (∑ t, d' t) ≤ dmax →
      loadNorm (fun e => x' e - xhat e) ≤
        Real.sqrt (2 * B / cmin) * Real.sqrt (demandDistance d d')) := by
          -- key identity
          have key : ∀ (dd : T → ℝ) (yy : T → Finset E → ℝ) (xx : E → ℝ), IsFeasible S dd yy xx →
              ∀ f : E → ℝ, ∑ e, f e * xx e = ∑ t, ∑ s ∈ S t, yy t s * ∑ e ∈ s, f e := by
            intro dd yy xx h f
            simp_rw [h.2.2, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun s _ => ?_)
            simp_rw [mul_ite, mul_zero]
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            exact Finset.sum_congr rfl (fun e _ => mul_comm _ _)
          have decomp : ∀ (da db : T → ℝ) (ya yb : T → Finset E → ℝ) (a b : E → ℝ),
              IsFeasible S da ya a → IsFeasible S db yb b →
              ∑ e, (C e (a e) - C e (b e)) * (a e - b e) =
                ∑ t, ((∑ s ∈ S t, ya t s * ∑ e ∈ s, C e (a e)) - (∑ s ∈ S t, yb t s * ∑ e ∈ s, C e (a e))
                  - (∑ s ∈ S t, ya t s * ∑ e ∈ s, C e (b e)) + (∑ s ∈ S t, yb t s * ∑ e ∈ s, C e (b e))) := by
            intro da db ya yb a b ha hb
            have e1 := key da ya a ha (fun e => C e (a e))
            have e2 := key db yb b hb (fun e => C e (a e))
            have e3 := key da ya a ha (fun e => C e (b e))
            have e4 := key db yb b hb (fun e => C e (b e))
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            rw [← e1, ← e2, ← e3, ← e4]
            simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
            ring
          have upper : ∀ (t : T) (yy : Finset E → ℝ) (c : Finset E → ℝ) (ε a : ℝ),
              (∀ s ∈ S t, 0 ≤ yy s) → a = ∑ s ∈ S t, yy s →
              (∀ s ∈ S t, ∀ s' ∈ S t, 0 < yy s → c s ≤ c s' + ε) →
              ∀ s1 ∈ S t, ∑ s ∈ S t, yy s * c s ≤ a * c s1 + ε * a := by
            intro t yy c ε a hy ha hw s1 hs1
            calc ∑ s ∈ S t, yy s * c s ≤ ∑ s ∈ S t, yy s * (c s1 + ε) := by
                  refine Finset.sum_le_sum (fun s hs => ?_)
                  rcases (hy s hs).lt_or_eq with h | h
                  · exact mul_le_mul_of_nonneg_left (hw s hs s1 hs1 h) h.le
                  · rw [← h]; simp
              _ = a * c s1 + ε * a := by rw [← Finset.sum_mul, ← ha]; ring
          have lower : ∀ (t : T) (yy : Finset E → ℝ) (c : Finset E → ℝ) (a : ℝ),
              (∀ s ∈ S t, 0 ≤ yy s) → a = ∑ s ∈ S t, yy s →
              ∀ s1 ∈ S t, (∀ s ∈ S t, c s1 ≤ c s) → a * c s1 ≤ ∑ s ∈ S t, yy s * c s := by
            intro t yy c a hy ha s1 hs1 hmin
            rw [ha, Finset.sum_mul]
            exact Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hmin s hs) (hy s hs))
          have loadIcc : ∀ (dd : T → ℝ) (yy : T → Finset E → ℝ) (xx : E → ℝ), IsFeasible S dd yy xx →
              ∑ t, dd t ≤ dmax → ∀ e, xx e ∈ Set.Icc 0 dmax := by
            intro dd yy xx h hdd e
            rw [h.2.2 e]
            constructor
            · refine Finset.sum_nonneg (fun t _ => Finset.sum_nonneg (fun s hs => ?_))
              split_ifs
              · exact h.2.1 t s hs
              · exact le_refl _
            · refine le_trans ?_ hdd
              refine Finset.sum_le_sum (fun t _ => ?_)
              rw [h.1 t]
              refine Finset.sum_le_sum (fun s hs => ?_)
              split_ifs
              · exact le_refl _
              · exact h.2.1 t s hs
          have strong : ∀ e a b, a ∈ Set.Icc 0 dmax → b ∈ Set.Icc 0 dmax →
              cmin * (a - b) ^ 2 ≤ (C e a - C e b) * (a - b) := by
            intro e a b ha hb
            have hmono : MonotoneOn (fun z => C e z - cmin * z) (Set.Icc 0 dmax) := by
              apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => D e z - cmin) (convex_Icc 0 dmax)
              · intro z hz
                exact ((hderiv e z hz).continuousWithinAt).sub (continuousWithinAt_const.mul continuousWithinAt_id)
              · intro z hz
                rw [interior_Icc] at hz
                have hz' : z ∈ Set.Icc 0 dmax := Set.Ioo_subset_Icc_self hz
                have h1 : HasDerivAt (C e) (D e z) z :=
                  (hderiv e z hz').hasDerivAt (Icc_mem_nhds hz.1 hz.2)
                have h2 : HasDerivAt (fun z => C e z - cmin * z) (D e z - cmin) z := by
                  have h3 := h1.sub ((hasDerivAt_id z).const_mul cmin)
                  simp only [id, mul_one] at h3
                  exact h3
                exact h2.hasDerivWithinAt
              · intro z hz
                rw [interior_Icc] at hz
                have := hlower e z (Set.Ioo_subset_Icc_self hz)
                linarith
            rcases le_total a b with hab | hab
            · have := hmono ha hb hab
              simp only at this
              nlinarith
            · have := hmono hb ha hab
              simp only at this
              nlinarith
          have final : ∀ (a : E → ℝ) (K : ℝ), (∀ e, a e ∈ Set.Icc 0 dmax) →
              ∑ e, (C e (a e) - C e (xhat e)) * (a e - xhat e) ≤ K →
              loadNorm (fun e => a e - xhat e) ≤ Real.sqrt (K / cmin) := by
            intro a K ha hK
            have hx : ∀ e, xhat e ∈ Set.Icc 0 dmax := loadIcc d yhat xhat heq.1 hd
            have h1 : cmin * ∑ e, (a e - xhat e) ^ 2 ≤ K := by
              rw [Finset.mul_sum]
              exact le_trans (Finset.sum_le_sum (fun e _ => strong e (a e) (xhat e) (ha e) (hx e))) hK
            unfold loadNorm
            apply Real.sqrt_le_sqrt
            rw [le_div_iff₀ hcmin]
            linarith
          -- cost of a strategy
          refine ⟨?_, ?_⟩
          · intro ε y x hw
            obtain ⟨hε, hfeas, hwar⟩ := hw
            apply final x (ε * dmax) (loadIcc d y x hfeas hd)
            rw [decomp d d y yhat x xhat hfeas heq.1]
            calc _ ≤ ∑ t, ε * d t := by
                  refine Finset.sum_le_sum (fun t _ => ?_)
                  obtain ⟨s1, hs1, hmin1⟩ := Finset.exists_min_image (S t) (fun s => ∑ e ∈ s, C e (x e)) (hS t)
                  obtain ⟨s0, hs0, hmin0⟩ := Finset.exists_min_image (S t) (fun s => ∑ e ∈ s, C e (xhat e)) (hS t)
                  have A := upper t (y t) (fun s => ∑ e ∈ s, C e (x e)) ε (d t) (hfeas.2.1 t) (hfeas.1 t)
                    (fun s hs s' hs' h => hwar t s hs s' hs' h) s1 hs1
                  have B' := lower t (yhat t) (fun s => ∑ e ∈ s, C e (x e)) (d t) (heq.1.2.1 t) (heq.1.1 t)
                    s1 hs1 hmin1
                  have C' := upper t (yhat t) (fun s => ∑ e ∈ s, C e (xhat e)) 0 (d t) (heq.1.2.1 t) (heq.1.1 t)
                    (fun s hs s' hs' h => by simpa using heq.2 t s hs s' hs' h) s0 hs0
                  have D' := lower t (y t) (fun s => ∑ e ∈ s, C e (xhat e)) (d t) (hfeas.2.1 t) (hfeas.1 t)
                    s0 hs0 hmin0
                  linarith
              _ = ε * ∑ t, d t := by rw [Finset.mul_sum]
              _ ≤ ε * dmax := mul_le_mul_of_nonneg_left hd hε
          · intro d' y' x' hw hd'
            have hDist : 0 ≤ demandDistance d d' :=
              Finset.sum_nonneg (fun t _ => abs_nonneg _)
            have hx'I := loadIcc d' y' x' hw.1 hd'
            have hxI := loadIcc d yhat xhat heq.1 hd
            have hcostB : ∀ (a : E → ℝ), (∀ e, a e ∈ Set.Icc 0 dmax) → ∀ t, ∀ s ∈ S t,
                0 ≤ ∑ e ∈ s, C e (a e) ∧ ∑ e ∈ s, C e (a e) ≤ B := by
              intro a ha t s hs
              refine ⟨Finset.sum_nonneg (fun e _ => (hC e).2.2 _ (ha e).1), le_trans ?_ (hB t s hs)⟩
              exact Finset.sum_le_sum (fun e _ => (hC e).2.1 (ha e).1 (le_trans (ha e).1 (ha e).2) (ha e).2)
            apply le_trans (final x' (2 * B * demandDistance d d') hx'I ?_)
            · rw [← Real.sqrt_mul' _ hDist]
              apply le_of_eq
              congr 1
              ring
            rw [decomp d' d y' yhat x' xhat hw.1 heq.1]
            unfold demandDistance
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun t _ => ?_)
            obtain ⟨s1, hs1, hmin1⟩ := Finset.exists_min_image (S t) (fun s => ∑ e ∈ s, C e (x' e)) (hS t)
            obtain ⟨s0, hs0, hmin0⟩ := Finset.exists_min_image (S t) (fun s => ∑ e ∈ s, C e (xhat e)) (hS t)
            have A := upper t (y' t) (fun s => ∑ e ∈ s, C e (x' e)) 0 (d' t) (hw.1.2.1 t) (hw.1.1 t)
              (fun s hs s' hs' h => by simpa using hw.2 t s hs s' hs' h) s1 hs1
            have B' := lower t (yhat t) (fun s => ∑ e ∈ s, C e (x' e)) (d t) (heq.1.2.1 t) (heq.1.1 t)
              s1 hs1 hmin1
            have C' := upper t (yhat t) (fun s => ∑ e ∈ s, C e (xhat e)) 0 (d t) (heq.1.2.1 t) (heq.1.1 t)
              (fun s hs s' hs' h => by simpa using heq.2 t s hs s' hs' h) s0 hs0
            have D' := lower t (y' t) (fun s => ∑ e ∈ s, C e (xhat e)) (d' t) (hw.1.2.1 t) (hw.1.1 t)
              s0 hs0 hmin0
            obtain ⟨c1lo, c1hi⟩ := hcostB x' hx'I t s1 hs1
            obtain ⟨c0lo, c0hi⟩ := hcostB xhat hxI t s0 hs0
            have ab1 := le_abs_self (d' t - d t)
            have ab2 := neg_abs_le (d' t - d t)
            have ab3 := abs_nonneg (d' t - d t)
            simp only [zero_mul, add_zero] at A C'
            nlinarith
