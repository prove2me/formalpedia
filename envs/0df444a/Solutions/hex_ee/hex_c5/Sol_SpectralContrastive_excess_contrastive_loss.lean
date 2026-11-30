-- Prove2me | solution 1 for SpectralContrastive.excess_contrastive_loss
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:09:24.564061+00:00
-- url     : https://prove2.me/submissions/12201fc2-d240-4fd4-9fb9-729e48d6b778

import Mathlib
import Definitions.hex_3f.hex_c7.Def_SpectralContrastive_Basic

open Matrix

namespace SpectralContrastive

theorem _root_.solution :
    ∃ C : ℝ, ∀ (Xbar X : Type) [Fintype Xbar] [Fintype X] [DecidableEq X] (k n : ℕ)
      (P : Xbar → ℝ) (A : Xbar → X → ℝ), IsAugModel P A → 2 ≤ n →
      ∀ (F : Set (X → Fin k → ℝ)) (κ : ℝ), 0 < κ → (∀ f ∈ F, ∀ x i, |f x i| ≤ κ) →
      ∀ fstar ∈ F, (∀ f' : X → Fin k → ℝ, scLoss P A fstar ≤ scLoss P A f') →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      1 - δ ≤ datasetProb P (fun d : Fin n → Xbar =>
        ∀ fhat ∈ F, (∀ f ∈ F, empLoss A d fhat ≤ empLoss A d f) →
          scLoss P A fhat ≤ scLoss P A fstar +
            C * (k ^ 2 * κ ^ 3 + k * κ) * rademacher F (n / 2) +
            C * (k * κ ^ 2 + k ^ 2 * κ ^ 4) * (Real.sqrt (Real.log (2 / δ) / n) + δ)) := by
  classical
  have concentration {Z : Type} [Fintype Z] [Nonempty Z] (p : Z → ℝ)
      (pn : ∀ z, 0 ≤ p z) (hprob : ∑ z, p z = 1) (m : ℕ) (D : (Fin m → Z) → ℝ)
      (c ε : ℝ) (hm : 0 < (m:ℝ)) (hc : 0 < c) (hε : 0 < ε)
      (changeD : ∀ S i z, |D S - D (Function.update S i z)| ≤ c) :
      let ED := ∑ S, (∏ i, p (S i)) * D S
      (∑ S : Fin m → Z, (∏ i, p (S i)) * (if ED + ε ≤ D S then 1 else 0)) ≤
        Real.exp (-2*ε^2/((m:ℝ)*c^2)) := by
    letI : MeasurableSpace Z := ⊤
    haveI : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
    let pm : PMF Z := PMF.ofFintype (fun z => ENNReal.ofReal (p z)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => pn i),hprob,ENNReal.ofReal_one])
    let μ := pm.toMeasure
    have c0 := hc.le
    let av (n : ℕ) (f : (Fin n → Z) → ℝ) := ∑ S, (∏ i, p (S i))*f S
    have av1 (n : ℕ) : (∑ S : Fin n → Z, ∏ i, p (S i)) = 1 := by
      rw [← Fintype.prod_sum]
      rw [show (∑ z : Z, p z) = 1 from hprob]
      simp
    have splitAv (n : ℕ) (f : (Fin (n+1) → Z) → ℝ) :
        av (n+1) f = ∑ z, p z * av n (fun S => f (Fin.cons z S)) := by
      unfold av
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Z)).sum_comp, Fintype.sum_prod_type]
      simp [Fin.consEquiv,Fin.prod_univ_succ,Finset.mul_sum,mul_assoc]
      all_goals first | rfl | congr 1 <;> ext <;> simp
    have oneInt (f : Z → ℝ) : ∫ z, f z ∂μ = ∑ z, p z*f z := by
      rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
      apply Finset.sum_congr rfl
      intro z _
      change (μ {z}).toReal * f z = _
      rw [pm.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      rw [show pm z = ENNReal.ofReal (p z) from rfl,ENNReal.toReal_ofReal (pn _)]
    have oneMoment (g : Z → ℝ) (hg : ∀ x y, g x ≤ g y+c) (t : ℝ) :
        ∑ z, p z*Real.exp (t*g z) ≤ Real.exp (t*(∑ z, p z*g z)+c^2*t^2/8) := by
      let lo := ⨅ z, g z
      have hb : ∀ z, g z ∈ Set.Icc lo (lo+c) := by
        intro z
        refine ⟨ciInf_le (Set.finite_range g).bddBelow z,?_⟩
        apply sub_le_iff_le_add.mp
        exact le_ciInf fun y => by linarith only [hg z y]
      have subg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
        Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall hb)
      have mg := subg.mgf_le t
      unfold ProbabilityTheory.mgf at mg
      simp only [oneInt,add_sub_cancel_left,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,
        coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg c0] at mg
      let M := ∑ z, p z*g z
      calc
        _ = Real.exp (t*M) * ∑ z, p z*Real.exp (t*(g z-M)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          rw [mul_left_comm,← Real.exp_add]
          congr 2
          ring
        _ ≤ Real.exp (t*M) * Real.exp ((c/2)^2*t^2/2) :=
          mul_le_mul_of_nonneg_left mg (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [M]; ring
    have tensor (n : ℕ) (f : (Fin n → Z) → ℝ)
        (hf : ∀ S i z, |f S - f (Function.update S i z)| ≤ c) (t : ℝ) :
        av n (fun S => Real.exp (t*f S)) ≤ Real.exp (t*av n f + n*(c^2*t^2/8)) := by
      induction n with
      | zero => simp [av]
      | succ n ih =>
        let g := fun z => av n (fun S => f (Fin.cons z S))
        have osc (x y : Z) : g x ≤ g y+c := by
          have hh (S : Fin n → Z) : f (Fin.cons x S) ≤ f (Fin.cons y S)+c := by
            have h := hf (Fin.cons x S) 0 y
            rw [Fin.update_cons_zero] at h
            linarith only [(abs_le.mp h).2]
          calc
            _ ≤ av n (fun S => f (Fin.cons y S)+c) :=
              Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hh S) (Finset.prod_nonneg fun i _ => pn _)
            _ = _ := by simp only [g,av,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,av1,one_mul]
        let V := c^2*t^2/8
        have each (z : Z) : av n (fun S => Real.exp (t*f (Fin.cons z S))) ≤
            Real.exp (t*g z+n*V) := by
          apply ih
          intro S i y
          simpa only [Fin.cons_update] using hf (Fin.cons z S) i.succ y
        rw [splitAv,splitAv]
        calc
          _ ≤ ∑ z, p z*Real.exp (t*g z+n*V) :=
            Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (each z) (pn z)
          _ = (∑ z, p z*Real.exp (t*g z))*Real.exp (n*V) := by
            simp only [Real.exp_add,← mul_assoc,Finset.sum_mul]
          _ ≤ Real.exp (t*(∑ z, p z*g z)+V)*Real.exp (n*V) :=
            mul_le_mul_of_nonneg_right (oneMoment g osc t) (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add]; congr 1; dsimp only [V,g]; push_cast; ring
    let t := 4*ε / ((m:ℝ)*c^2)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    let u := t*(av m D+ε)
    have point (S : Fin m → Z) : (if av m D+ε ≤ D S then 1 else 0) ≤
        Real.exp (t*D S) * Real.exp (-u) := by
      rw [← Real.exp_add]
      split_ifs with h
      · apply Real.one_le_exp_iff.mpr
        dsimp [u]
        linarith only [mul_le_mul_of_nonneg_left h ht]
      · exact (Real.exp_pos _).le
    apply (Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (point S)
      (Finset.prod_nonneg (s := Finset.univ) fun i _ => pn (S i))).trans
    simp only [← mul_assoc, ← Finset.sum_mul]
    apply (mul_le_mul_of_nonneg_right (tensor m D changeD t) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    dsimp only [u,t]
    field_simp
    <;> ring
  refine ⟨128, ?_⟩
  intro Xbar X _ _ _ k n P A hM hn F κ hκ hF fstar hstar hmin δ hδ hδ'
  have mass : ∑ d : Fin n → Xbar, ∏ i, P (d i) = 1 := by
    simpa [hM.2.1] using (Finset.sum_prod_piFinset (ι := Fin n) Finset.univ (fun _ xb => P xb))
  by_cases hk : k = 0
  · subst k
    have uniqueF (f : X → Fin 0 → ℝ) : f = fstar := Subsingleton.elim _ _
    simp [datasetProb, mass, scLoss]
    linarith
  · let I := Fin n
    have orbit (H : I → I → ℝ) (i j u v : I) (hij : i ≠ j) (huv : u ≠ v) :
        (∑ π : Equiv.Perm I, H (π i) (π j)) = ∑ π : Equiv.Perm I, H (π u) (π v) := by
      let s := Equiv.swap i u
      have hs : s i = u := Equiv.swap_apply_left _ _
      have hsj : s j ≠ u := fun h => hij (s.injective (hs.trans h.symm))
      let t := s.trans (Equiv.swap (s j) v)
      have ht1 : t i = u := by simp [t, hs, Equiv.swap_apply_of_ne_of_ne hsj.symm huv]
      have ht2 : t j = v := by simp [t]
      let e : Equiv.Perm I ≃ Equiv.Perm I :=
        ⟨fun π => t.trans π, fun π => t.symm.trans π, by intro π; ext; simp,
         by intro π; ext; simp⟩
      simpa [e, ht1, ht2] using
        ((e.sum_comp (fun π : Equiv.Perm I => H (π i) (π j))).symm)
    have permMean (H : I → I → ℝ) (hd : ∀ i, H i i = 0)
        (i j : I) (hij : i ≠ j) :
        (∑ π : Equiv.Perm I, H (π i) (π j)) * (n : ℝ) * ((n : ℝ)-1) =
          (n.factorial : ℝ) * ∑ u, ∑ v, H u v := by
      let P := ∑ π : Equiv.Perm I, H (π i) (π j)
      have h (u v : I) : (∑ π : Equiv.Perm I, H (π u) (π v)) = if u = v then 0 else P := by
        split_ifs with huv
        · subst v; simp [hd]
        · exact (orbit H i j u v hij huv).symm
      have total (π : Equiv.Perm I) : (∑ u, ∑ v, H (π u) (π v)) = ∑ u, ∑ v, H u v := by
        simp_rw [Equiv.sum_comp π (H _)]
        exact Equiv.sum_comp π (fun u : I => ∑ v, H u v)
      have row (u : I) : (∑ v : I, if u = v then 0 else P) = ((n : ℝ)-1)*P := by
        have h' (v : I) : (if u = v then 0 else P) = P - (if u = v then P else 0) := by
          split_ifs <;> simp
        simp_rw [h']
        simp [Finset.sum_sub_distrib, I]
        <;> ring
      have e : (∑ u, ∑ v, ∑ π : Equiv.Perm I, H (π u) (π v)) =
          ∑ π : Equiv.Perm I, ∑ u, ∑ v, H (π u) (π v) := by
        conv_lhs => enter [2,u]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      simp_rw [h, row, total] at e
      simp [I, Fintype.card_perm] at e
      dsimp [P] at *
      linear_combination e
    let m := n / 2
    have hm : 0 < m := by dsimp [m]; omega
    let left (i : Fin m) : I := ⟨2*i.val, by dsimp [m] at i; omega⟩
    let right (i : Fin m) : I := ⟨2*i.val+1, by dsimp [m] at i; omega⟩
    have pairing (L : I → ℝ) (Q : I → I → ℝ) :
        (1 / (n.factorial : ℝ)) * ∑ π : Equiv.Perm I,
          (1/(m:ℝ)) * ∑ i, (Q (π (left i)) (π (right i)) - 2*L (π (left i))) =
        -(2/(n:ℝ)) * ∑ u, L u +
        (1/((n:ℝ)*(n-1))) * ∑ u, ∑ v ∈ Finset.univ.filter (fun v => v ≠ u), Q u v := by
      let H (u v : I) := if v = u then 0 else Q u v - 2*L u
      have diff (π : Equiv.Perm I) (i : Fin m) : π (right i) ≠ π (left i) := by
        intro he
        have eq := congrArg Fin.val (π.injective he)
        dsimp [left,right] at eq
        omega
      have ne (i : Fin m) : left i ≠ right i := (diff (Equiv.refl _) i).symm
      have fp : (n.factorial : ℝ) ≠ 0 := by positivity
      have mp : (m : ℝ) ≠ 0 := by positivity
      have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have slot (i : Fin m) : (∑ π : Equiv.Perm I, H (π (left i)) (π (right i))) =
          (n.factorial : ℝ) * (∑ u, ∑ v, H u v) / ((n:ℝ)*(n-1)) := by
        apply (eq_div_iff (mul_pos (by linarith) (by linarith) : 0 < (n:ℝ)*(n-1)).ne').2
        rw [← mul_assoc]
        exact permMean H (by simp [H]) _ _ (ne i)
      have row (u : I) : (∑ v, H u v) =
          (∑ v ∈ Finset.univ.filter (fun v => v ≠ u), Q u v) - ((n:ℝ)-1)*(2*L u) := by
        have e (v : I) : H u v = (if v ≠ u then Q u v else 0) -
            (2*L u - (if v = u then 2*L u else 0)) := by
          by_cases h : v = u <;> simp [H,h]
        simp_rw [e]
        rw [Finset.sum_filter]
        simp [Finset.sum_sub_distrib,I]
        <;> ring
      have e (π : Equiv.Perm I) (i : Fin m) :
          Q (π (left i)) (π (right i)) - 2*L (π (left i)) = H (π (left i)) (π (right i)) := by
        simp [H, diff]
      simp_rw [e, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [slot, row, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [fp,mp,(by linarith : (n:ℝ) ≠ 0),(by linarith : (n:ℝ)-1 ≠ 0)]
      <;> ring
    clear orbit permMean
    let linear (f : X → Fin k → ℝ) (u : Xbar) :=
      ∑ x, ∑ y, A u x * A u y * ∑ l, f x l * f y l
    let quadratic (f : X → Fin k → ℝ) (u v : Xbar) :=
      ∑ x, ∑ y, A u x * A v y * (∑ l, f x l * f y l)^2
    have empPair (d : I → Xbar) (f : X → Fin k → ℝ) :
        empLoss A d f = (1/(n.factorial : ℝ)) * ∑ π : Equiv.Perm I,
          (1/(m:ℝ)) * ∑ i, (quadratic f (d (π (left i))) (d (π (right i))) -
            2 * linear f (d (π (left i)))) :=
      (pairing (fun u => linear f (d u)) (fun u v => quadratic f (d u) (d v))).symm
    clear pairing
    let H := ↥F
    haveI : Nonempty H := ⟨⟨fstar,hstar⟩⟩
    have contractSign (r u v : H → ℝ)
        (hc : ∀ i j, |v i - v j| ≤ |u i - u j|)
        (bp : BddAbove (Set.range fun i => r i + u i))
        (bm : BddAbove (Set.range fun i => r i - u i)) :
        (⨆ i, r i + v i) + (⨆ i, r i - v i) ≤
          (⨆ i, r i + u i) + (⨆ i, r i - u i) := by
      let B := (⨆ i, r i + u i) + (⨆ i, r i - u i)
      have pair (i j : H) : r i + v i + (r j - v j) ≤ B := by
        have h := (le_abs_self (v i - v j)).trans (hc i j)
        dsimp [B]
        by_cases e : u j ≤ u i
        · rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
          linarith only [h, le_ciSup bp i, le_ciSup bm j]
        · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))] at h
          linarith only [h, le_ciSup bp j, le_ciSup bm i]
      change _ ≤ B
      apply le_sub_iff_add_le.mp
      apply ciSup_le
      intro i
      apply le_sub_comm.mp
      apply ciSup_le
      intro j
      linarith only [pair i j]
    let sign (b : Bool) : ℝ := if b then 1 else -1
    let total (n : ℕ) (r : H → ℝ) (v : Fin n → H → ℝ) :=
      ∑ s : Fin n → Bool, ⨆ h, r h + ∑ i, sign (s i) * v i h
    have splitTotal (n : ℕ) (r : H → ℝ) (v : Fin (n+1) → H → ℝ) :
        total (n+1) r v = total n (fun h => r h + v 0 h) (fun i => v i.succ) +
          total n (fun h => r h - v 0 h) (fun i => v i.succ) := by
      unfold total
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp [Fin.consEquiv, Fin.sum_univ_succ, sign, ← add_assoc, sub_eq_add_neg]
    have contractTotal (n : ℕ) (r : H → ℝ) (u v : Fin n → H → ℝ)
        (C D : ℝ) (hr : ∀ h, |r h| ≤ D)
        (hu : ∀ i h, |u i h| ≤ C) (hv : ∀ i h, |v i h| ≤ C)
        (hc : ∀ i h j, |v i h - v i j| ≤ |u i h - u i j|) :
        total n r v ≤ total n r u := by
      induction n generalizing D r with
      | zero => simp [total]
      | succ n ih =>
        rw [splitTotal, splitTotal]
        let t := fun i : Fin n => u i.succ
        have first (b : ℝ) (hb : |b| = 1) :
            total n (fun h => r h + b*v 0 h) (fun i => v i.succ) ≤
              total n (fun h => r h + b*v 0 h) t := by
          apply ih (D := D+C)
          · intro h
            exact (abs_add_le ..).trans (add_le_add (hr h) (by simpa [abs_mul, hb] using hv 0 h))
          · exact fun i => hu i.succ
          · exact fun i => hv i.succ
          · exact fun i => hc i.succ
        have plus := first 1 (by simp)
        have minus := first (-1) (by simp)
        simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at plus minus
        apply (add_le_add plus minus).trans
        unfold total
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro s _
        let R := fun h => r h + ∑ i, sign (s i) * t i h
        have bound (h : H) : R h ≤ D + ∑ _ : Fin n, C := by
          apply add_le_add ((le_abs_self _).trans (hr h))
          apply Finset.sum_le_sum
          intro i _
          cases hs : s i <;> simp [sign] <;> linarith only [(abs_le.mp (hu i.succ h)).1,
            (abs_le.mp (hu i.succ h)).2, show t i h = u i.succ h from rfl]
        have ep : BddAbove (Set.range fun h => R h + u 0 h) :=
          ⟨_, Set.forall_mem_range.mpr fun h => add_le_add (bound h) ((abs_le.mp (hu 0 h)).2)⟩
        have em : BddAbove (Set.range fun h => R h - u 0 h) :=
          ⟨(D + ∑ _ : Fin n, C) + C, Set.forall_mem_range.mpr fun h => by
            linarith only [bound h, (abs_le.mp (hu 0 h)).1]⟩
        simpa only [R, t, sub_eq_add_neg, add_right_comm (r _) ] using
          contractSign R (u 0) (v 0) (hc 0) ep em
    clear splitTotal contractSign
    let score (v : Fin m → H → ℝ) (s : Fin m → Bool) (h : H) :=
      (1/(m:ℝ)) * ∑ i, sign (s i) * v i h
    let R (v : Fin m → H → ℝ) :=
      (1/2^m : ℝ) * ∑ s : Fin m → Bool, ⨆ h : H, score v s h
    let bd (v : Fin m → H → ℝ) := ∃ C : ℝ, ∀ i h, |v i h| ≤ C
    have sb {v} (b : bd v) (s) : BddAbove (Set.range (score v s)) := by
      obtain ⟨C,hC⟩ := b
      refine ⟨(1/(m:ℝ)) * ∑ _ : Fin m, C, Set.forall_mem_range.mpr fun h => ?_⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      cases e : s i <;> simp [sign, e] <;> linarith only [(abs_le.mp (hC i h)).1,(abs_le.mp (hC i h)).2]
    have sc (d : ℝ) (v : Fin m → H → ℝ) (s h) :
        score (fun i h => d*v i h) s h = d * score v s h := by
      simp only [score, mul_left_comm (sign _) d, ← Finset.mul_sum]
      ring
    have scaleR (d : ℝ) (hd : 0 ≤ d) (v) (bv : bd v) :
        R (fun i h => d*v i h) ≤ d * R v := by
      unfold R
      rw [mul_left_comm d, Finset.mul_sum _ _ d]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      apply ciSup_le
      intro h
      rw [sc]
      exact mul_le_mul_of_nonneg_left (le_ciSup (sb bv s) h) hd
    have convertR (v : Fin m → H → ℝ) :
        R v = (1/2^m : ℝ) * total m (fun _ => 0) (fun i h => (1/(m:ℝ))*v i h) := by
      simp only [R,total,score,zero_add,mul_left_comm (sign _) (1/(m:ℝ)), ← Finset.mul_sum]
    have lipR (u v : Fin m → H → ℝ) (bu : bd u) (bv : bd v) (d : ℝ) (hd : 0 ≤ d)
        (hc : ∀ i h j, |v i h - v i j| ≤ d * |u i h - u i j|) : R v ≤ d * R u := by
      apply le_trans _ (scaleR d hd u bu)
      rw [convertR, convertR]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      obtain ⟨C,hC⟩ := bu
      obtain ⟨D,hD⟩ := bv
      let t : ℝ := 1/(m:ℝ)
      have ht : 0 ≤ t := by dsimp [t]; positivity
      apply contractTotal (C := t * max (d*C) D) (D := 0)
      · simp
      · intro i h
        change |t*(d*u i h)| ≤ _
        rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hC i h) hd).trans (le_max_left ..)) ht
      · intro i h
        change |t*v i h| ≤ _
        rw [abs_mul,abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_left ((hD i h).trans (le_max_right ..)) ht
      · intro i h j
        simp only [← mul_sub, abs_mul,abs_of_nonneg hd]
        exact mul_le_mul_of_nonneg_left (hc i h j) (abs_nonneg _)
    have addR (u v : Fin m → H → ℝ) (bu : bd u) (bv : bd v) :
        R (fun i h => u i h + v i h) ≤ R u + R v := by
      unfold R
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      apply ciSup_le
      intro h
      exact (show score (fun i h => u i h + v i h) s h = score u s h + score v s h by
        simp [score, mul_add, Finset.sum_add_distrib]).le.trans
        (add_le_add (le_ciSup (sb bu s) h) (le_ciSup (sb bv s) h))
    have sqLip (x y B : ℝ) (hx : |x| ≤ B) (hy : |y| ≤ B) :
        |x^2-y^2| ≤ (2*B)*|x-y| := by
      rw [sq_sub_sq,abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (by linarith only [hx,hy])) (abs_nonneg _)
    have prodR (u v : Fin m → H → ℝ) (hu : ∀ i h, |u i h| ≤ κ) (hv : ∀ i h, |v i h| ≤ κ) :
        R (fun i h => u i h*v i h) ≤ 2*κ*(R u + R v) := by
      let p := fun i h => u i h + v i h
      let q := fun i h => u i h - v i h
      have hp (i h) : |p i h| ≤ 2*κ := (abs_add_le ..).trans (by linarith only [hu i h,hv i h])
      have hq (i h) : |q i h| ≤ 2*κ := (abs_sub ..).trans (by linarith only [hu i h,hv i h])
      have nv : bd (fun i h => -v i h) := ⟨κ, fun i h => by simpa using hv i h⟩
      have negR : R (fun i h => -v i h) ≤ R v := by
        simpa using lipR v (fun i h => -v i h) ⟨κ,hv⟩ nv 1 zero_le_one
          (fun i h j => by rw [neg_sub_neg,abs_sub_comm]; simp)
      have plus := addR u v ⟨κ,hu⟩ ⟨κ,hv⟩
      have minus : R q ≤ R u + R v := by
        simpa [q,sub_eq_add_neg] using (addR u _ ⟨κ,hu⟩ nv).trans (add_le_add_right negR (R u))
      let P := fun i h => p i h ^ 2
      let Q := fun i h => -(q i h ^ 2)
      have sqbd (x : ℝ) (hx : |x| ≤ 2*κ) : |x^2| ≤ (2*κ)^2 := by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hx _
      have bP : bd P := ⟨_,fun i h => sqbd _ (hp i h)⟩
      have bQ : bd Q := ⟨(2*κ)^2,fun i h => by simpa [Q] using sqbd _ (hq i h)⟩
      have RP := lipR p P ⟨_,hp⟩ bP (2*(2*κ)) (by positivity)
        (fun i h j => sqLip _ _ _ (hp i h) (hp i j))
      have RQ := lipR q Q ⟨_,hq⟩ bQ (2*(2*κ)) (by positivity)
        (fun i h j => by dsimp [Q]; rw [neg_sub_neg,abs_sub_comm]; exact sqLip _ _ _ (hq i h) (hq i j))
      have eq : (fun i h => u i h*v i h) = fun i h => (1/4:ℝ)*(P i h+Q i h) := by
        funext i h
        dsimp [P,Q,p,q]
        ring
      have both : bd (fun i h => P i h + Q i h) := by
        obtain ⟨x,hx⟩ := bP
        obtain ⟨y,hy⟩ := bQ
        exact ⟨x+y,fun i h => (abs_add_le ..).trans (add_le_add (hx i h) (hy i h))⟩
      rw [eq]
      apply (scaleR _ (by norm_num) _ both).trans
      have rp := mul_le_mul_of_nonneg_left plus (show 0 ≤ 2*(2*κ) by positivity)
      have rq := mul_le_mul_of_nonneg_left minus (show 0 ≤ 2*(2*κ) by positivity)
      change _ ≤ 2*(2*κ)*(R u+R v) at rp
      change 2*(2*κ)*R p ≤ _ at rp
      linarith only [addR P Q bP bQ,RP,RQ,rp,rq]
    let enc (x : X) (h : H) := h.val x
    let pred := enc
    let dot (u v : Fin k → ℝ) := ∑ i, u i*v i
    have er (l : Fin k) (z : Fin m → X) :
        R (fun i h => enc (z i) h l) ≤ rademacher F m := by
      unfold rademacher
      apply le_trans _ (le_ciSup (Set.finite_range _).bddAbove z)
      unfold R
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      let val := fun p : F × Fin k => (1/(m:ℝ)) * ∑ i, sign (s i) * p.1.1 (z i) p.2
      have bv : BddAbove (Set.range val) := by
        refine ⟨(1/(m:ℝ)) * ∑ _ : Fin m, κ, Set.forall_mem_range.mpr fun p => ?_⟩
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro i _
        cases e : s i <;> simp [sign,e] <;> linarith only [(abs_le.mp (hF _ p.1.2 (z i) p.2)).1,
          (abs_le.mp (hF _ p.1.2 (z i) p.2)).2]
      apply ciSup_le
      intro h
      exact le_ciSup bv (h,l)
    let comp := rademacher F m + rademacher F m
    have dotR (z y : Fin m → X) :
        R (fun i h => dot (pred (z i) h) (enc (y i) h)) ≤
          (k:ℝ)*(2*κ*comp) := by
      let v := fun (l : Fin k) (i : Fin m) (h : H) => pred (z i) h l * enc (y i) h l
      have bounds (l i h) : |v l i h| ≤ κ^2 := by
        rw [show v l i h = _ * _ from rfl,abs_mul,pow_two]
        exact mul_le_mul (hF _ h.2 _ l) (hF _ h.2 _ l) (abs_nonneg _) hκ.le
      have each (l : Fin k) : R (v l) ≤ 2*κ*comp :=
        (prodR _ _ (fun i h => (hF _ h.2 _ l)) (fun i h => (hF _ h.2 _ l))).trans
          (mul_le_mul_of_nonneg_left (add_le_add (er l z) (er l y)) (by positivity))
      have sumR (s : Finset (Fin k)) : R (fun i h => ∑ l ∈ s, v l i h) ≤ ∑ l ∈ s, R (v l) := by
        induction s using Finset.induction_on with
        | empty => simp [R,score]
        | insert l s hl ih =>
          simp only [Finset.sum_insert hl]
          apply (addR _ _ ⟨_,bounds l⟩ _).trans (add_le_add_right ih _)
          exact ⟨∑ _ ∈ s, κ^2,fun i h => (Finset.abs_sum_le_sum_abs ..).trans
            (Finset.sum_le_sum fun j _ => bounds j i h)⟩
      exact (sumR Finset.univ).trans ((Finset.sum_le_sum fun j _ => each j).trans_eq (by simp))
    let b := (k:ℝ)*κ^2
    have dotBound (h : H) (x y : X) : |dot (enc x h) (enc y h)| ≤ b := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      apply le_trans (Finset.sum_le_sum (g := fun _ => κ^2) ?_)
      · simp [b]
      · intro l _
        rw [abs_mul,pow_two]
        exact mul_le_mul (hF _ h.2 x l) (hF _ h.2 y l) (abs_nonneg _) hκ.le
    let loss := fun (S : Fin m → X × X × X) (i : Fin m) (h : H) =>
      (dot (enc (S i).1 h) (enc (S i).2.2 h))^2 + -(2*dot (enc (S i).1 h) (enc (S i).2.1 h))
    let L := (4*(k:ℝ)^2*κ^3+4*k*κ)*comp
    have lossR (S : Fin m → X × X × X) : R (loss S) ≤ L := by
      let d := fun (y : Fin m → X) i h => dot (pred (S i).1 h) (enc (y i) h)
      let pos := fun i => d (fun j => (S j).2.1) i
      let neg := fun i => d (fun j => (S j).2.2) i
      have dd (y i) (h : H) : |d y i h| ≤ b := dotBound h _ _
      have posb (i h) : |pos i h| ≤ b := dd (fun j => (S j).2.1) i h
      have negb (i h) : |neg i h| ≤ b := dd (fun j => (S j).2.2) i h
      have sqb : bd (fun i h => neg i h ^ 2) :=
        ⟨b^2,fun i h => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (negb i h) _⟩
      have linb : bd (fun i h => -(2*pos i h)) :=
        ⟨2*b, fun i h => by
          rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_left (posb i h) (by norm_num)⟩
      have sq := lipR neg _ ⟨b,negb⟩ sqb (2*b) (by dsimp [b]; positivity)
        (fun i h j => sqLip _ _ _ (negb i h) (negb i j))
      have lin := lipR pos _ ⟨b,posb⟩ linb 2 (by norm_num)
        (fun i h j => by rw [neg_sub_neg,← mul_sub,abs_mul,abs_sub_comm (pos i j)]; norm_num)
      have h := (addR _ _ sqb linb).trans (add_le_add sq lin)
      change R (fun i h => neg i h^2 + -(2*pos i h)) ≤ L
      apply h.trans
      have dp : R pos ≤ (k:ℝ)*(2*κ*comp) := dotR (fun i => (S i).1) (fun i => (S i).2.1)
      have dn : R neg ≤ (k:ℝ)*(2*κ*comp) := dotR (fun i => (S i).1) (fun i => (S i).2.2)
      apply (add_le_add (mul_le_mul_of_nonneg_left dn (by dsimp [b]; positivity))
        (mul_le_mul_of_nonneg_left dp (by norm_num : (0:ℝ) ≤ 2))).trans
      dsimp only [L,b]
      ring_nf <;> exact le_rfl
    clear dotR prodR sqLip addR scaleR convertR contractTotal total
    have transfer {Z : Type} [Fintype Z]
        (w : (I → Xbar) → Z → ℝ) (bad : Z → Prop) [DecidablePred bad]
        (w0 : ∀ d z, 0 ≤ w d z) (w1 : ∀ d, ∑ z, w d z = 1)
        (risk : Z → H → ℝ) (pop : H → ℝ) (a B : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B)
        (mix : ∀ d h, (empLoss A d h.val - empLoss A d fstar) = ∑ z, w d z * risk z h)
        (good : ∀ z, ¬ bad z → ∀ h, |pop h - risk z h| ≤ a)
        (all : ∀ z h, |pop h - risk z h| ≤ B)
        (tail : (∑ d : I → Xbar, (∏ i, P (d i)) *
          ∑ z, w d z * (if bad z then 1 else 0)) ≤ δ^2) :
        1 - δ ≤ datasetProb P (fun d : I → Xbar =>
          ∀ h : H, |pop h - (empLoss A d h.val - empLoss A d fstar)| ≤ a + δ*B) := by
      let q (d : I → Xbar) := ∑ z, w d z * (if bad z then 1 else 0)
      have q0 (d) : 0 ≤ q d := Finset.sum_nonneg fun z _ =>
        mul_nonneg (w0 d z) (by split <;> norm_num)
      have dev (d) (hd : q d ≤ δ) (h : H) :
          |pop h - (empLoss A d h.val - empLoss A d fstar)| ≤ a + δ*B := by
        have e : pop h - (empLoss A d h.val - empLoss A d fstar) = ∑ z, w d z * (pop h - risk z h) := by
          rw [mix]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w1, one_mul]
        rw [e]
        apply (Finset.abs_sum_le_sum_abs ..).trans
        calc
          _ ≤ ∑ z, (w d z*a + w d z*(if bad z then 1 else 0)*B) := by
            refine Finset.sum_le_sum fun z _ => ?_
            rw [abs_mul, abs_of_nonneg (w0 d z)]
            by_cases hz : bad z
            · simp only [if_pos hz,mul_one]
              exact (mul_le_mul_of_nonneg_left (all z h) (w0 d z)).trans
                (le_add_of_nonneg_left (mul_nonneg (w0 d z) ha))
            · simp only [if_neg hz,mul_zero,zero_mul,add_zero]
              exact mul_le_mul_of_nonneg_left (good z hz h) (w0 d z)
          _ = a + q d*B := by rw [Finset.sum_add_distrib, ← Finset.sum_mul,
                                     ← Finset.sum_mul, w1, one_mul]
          _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hd hB) _
      let ok (d : I → Xbar) := ∀ h : H, |pop h - (empLoss A d h.val - empLoss A d fstar)| ≤ a + δ*B
      have pt (d) : δ * (1 - (if ok d then 1 else 0)) ≤ q d := by
        split_ifs with h
        · simpa using q0 d
        · simp only [sub_zero,mul_one]
          exact le_of_not_ge (fun hq => h (dev d hq))
      have total : (∑ d : I → Xbar, (∏ i, P (d i)) * (δ * (1 - (if ok d then 1 else 0)))) ≤
          ∑ d : I → Xbar, (∏ i, P (d i)) * q d := Finset.sum_le_sum (fun d _ =>
        mul_le_mul_of_nonneg_left (pt d) (Finset.prod_nonneg fun i _ => hM.1 (d i)))
      have bound := total.trans tail
      have eqn (d : I → Xbar) : (∏ i, P (d i)) * (δ * (1 - (if ok d then 1 else 0))) =
          δ * ((∏ i, P (d i)) - (∏ i, P (d i)) * (if ok d then 1 else 0)) := by ring
      simp only [eqn, ← Finset.mul_sum, Finset.sum_sub_distrib] at bound
      change δ * ((∑ d : Fin n → Xbar, ∏ i, P (d i)) - _) ≤ _ at bound
      rw [mass] at bound
      change 1 - δ ≤ ∑ d : I → Xbar, (∏ i, P (d i)) * (if ok d then 1 else 0)
      by_contra! he
      linarith only [bound, mul_lt_mul_of_pos_left he hδ]
    have marginal {J : Type} [Fintype J] (e : J ↪ I) (g : J → Xbar → ℝ) :
        (∑ d : I → Xbar, (∏ i, P (d i)) * ∏ j, g j (d (e j))) =
        ∏ j, ∑ x, P x * g j x := by
      let G (i : I) (x : Xbar) := ∏ j, if e j = i then g j x else 1
      have atImage (j : J) (x) : G (e j) x = g j x := by simp [G]
      have outside (i : I) (hi : ∀ j, e j ≠ i) (x) : G i x = 1 := by simp [G,hi]
      have extend (f : I → ℝ) (h : ∀ i, (∀ j, e j ≠ i) → f i = 1) :
          (∏ i, f i) = ∏ j, f (e j) := by
        let s := Finset.univ.map e
        rw [← Finset.prod_subset (Finset.subset_univ s) (fun i _ hi => h i (fun j hj =>
          hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,hj⟩)))]
        exact Finset.prod_map _ _ _
      have rewriteD (d : I → Xbar) : (∏ i, P (d i)) * ∏ j, g j (d (e j)) =
          ∏ i, (P (d i) * G i (d i)) := by
        rw [Finset.prod_mul_distrib,extend (fun i => G i (d i)) (fun i hi => outside i hi _)]
        simp_rw [atImage]
      simp_rw [rewriteD]
      rw [← Fintype.prod_sum (fun i x => P x * G i x)]
      rw [extend (fun i => ∑ x, P x * G i x) (fun i hi => by simp [outside i hi,hM.2.1])]
      simp_rw [atImage]
    let Z := X × X × X
    let kernel (u v : Xbar) (z : Z) := (A u z.1 * A u z.2.1) * A v z.2.2
    let tprob (z : Z) := (∑ u, P u * (A u z.1 * A u z.2.1)) * ∑ v, P v * A v z.2.2
    have joint (π : Equiv.Perm I) (S : Fin m → Z) :
        (∑ d : I → Xbar, (∏ i, P (d i)) *
          ∏ j, kernel (d (π (left j))) (d (π (right j))) (S j)) =
        ∏ i, tprob (S i) := by
      let idx : Fin m ⊕ Fin m → I := Sum.elim left right
      have inj : Function.Injective idx := by
        intro a b he
        cases a <;> cases b <;> have e := congrArg Fin.val he <;>
          dsimp [idx,left,right] at e <;> first | congr 1; apply Fin.ext; omega | omega
      let emb : (Fin m ⊕ Fin m) ↪ I := ⟨fun j => π (idx j), π.injective.comp inj⟩
      let g : (Fin m ⊕ Fin m) → Xbar → ℝ := Sum.elim
        (fun j u => A u (S j).1 * A u (S j).2.1) (fun j v => A v (S j).2.2)
      simpa only [Fintype.prod_sum_type, g, Sum.elim_inl, Sum.elim_inr,
        emb, Function.Embedding.coeFn_mk, idx, kernel, tprob, Finset.prod_mul_distrib]
        using marginal emb g
    clear marginal
    have kmass (u v) : ∑ z, kernel u v z = 1 := by
      simp [Z,Fintype.sum_prod_type,kernel,← Finset.mul_sum,hM.2.2.2.1]
    let single (h : H) (z : Z) := (dot (enc z.1 h) (enc z.2.2 h))^2 +
      -(2*dot (enc z.1 h) (enc z.2.1 h))
    have kmean (u v) (h : H) : ∑ z, kernel u v z * single h z =
        quadratic h.val u v - 2*linear h.val u := by
      simp only [Z,Fintype.sum_prod_type,kernel,single,quadratic,linear, enc,dot]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      let D (y : X) := ∑ l, h.val x l * h.val y l
      change (∑ y, ∑ z, (A u x*A u y * A v z)*(D z^2 + -(2*D y))) = _
      have e (y z) : (A u x*A u y * A v z)*(D z^2 + -(2*D y)) =
          A u y * (A u x * A v z * D z^2) - A v z * (2*(A u x*A u y*D y)) := by ring
      simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hM.2.2.2.1,one_mul,D]
    let val (S : Fin m → Z) (h : H) := (1/(m:ℝ))*∑ i, single h (S i)
    have integrate (p : Fin m → (X × X × X) → ℝ) (hp : ∀ j, ∑ y, p j y = 1)
        (i : Fin m) (H : (X × X × X) → ℝ) :
        ∑ v : Fin m → (X × X × X), (∏ j, p j (v j)) * H (v i) = ∑ y, p i y * H y := by
      have e (v : Fin m → (X × X × X)) : (∏ j, p j (v j)) * H (v i) =
          ∏ j, (p j (v j) * (if j = i then H (v j) else 1)) := by
        rw [Finset.prod_mul_distrib]
        simp
      simp_rw [e]
      rw [← Fintype.prod_sum (fun (j : Fin m) (y : X × X × X) => p j y * (if j = i then H y else 1))]
      have q (j : Fin m) : (∑ y, p j y * (if j = i then H y else 1)) =
          if j = i then ∑ y, p i y * H y else 1 := by
        split_ifs with h
        · subst j; simp
        · simp [h, hp]
      simp_rw [q]
      simp
    have meanVal (p : Fin m → Z → ℝ) (hp : ∀ j, ∑ z, p j z = 1) (h : H) :
        (∑ S : Fin m → Z, (∏ j, p j (S j)) * val S h) =
        (1/(m:ℝ))*∑ i, ∑ z, p i z * single h z := by
      simp only [val, mul_left_comm _ (1/(m:ℝ)), ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => integrate p hp i (single h)
    let cond (d : I → Xbar) (π : Equiv.Perm I) (S : Fin m → Z) :=
      ∏ j, kernel (d (π (left j))) (d (π (right j))) (S j)
    let w (d : I → Xbar) (S : Fin m → Z) :=
      (1/(n.factorial : ℝ))*∑ π, cond d π S
    have condMean (d : I → Xbar) (h : H) :
        empLoss A d h.val = ∑ S, w d S * val S h := by
      rw [empPair]
      conv_rhs =>
        simp only [w,mul_assoc,← Finset.mul_sum,Finset.sum_mul]
        enter [2]
        rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      symm
      exact (meanVal _ (fun i => kmass _ _) h).trans (by simp_rw [kmean])

    clear integrate empPair
    have jointOne (z : Z) : tprob z = ∑ u, ∑ v, P u * P v * kernel u v z := by
      unfold tprob kernel
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have pn (z : Z) : 0 ≤ tprob z := by
      dsimp [tprob]
      exact mul_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg (hM.1 u)
        (mul_nonneg (hM.2.2.1 _ _) (hM.2.2.1 _ _))) (Finset.sum_nonneg fun u _ =>
          mul_nonneg (hM.1 u) (hM.2.2.1 _ _))
    have commuteKernel (T : Z → ℝ) :
        (∑ z, tprob z * T z) = ∑ u, ∑ v, P u * P v * ∑ z, kernel u v z * T z := by
      simp_rw [jointOne,Finset.sum_mul,Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    have hprob : ∑ z, tprob z = 1 := by
      simpa [kmass, ← Finset.mul_sum, hM.2.1] using commuteKernel (fun _ => 1)
    have tupleMean (h : H) : (∑ z, tprob z * single h z) = scLoss P A h.val := by
      rw [commuteKernel]
      simp_rw [kmean,mul_sub,Finset.sum_sub_distrib]
      have neg (u) : (∑ v, P u * P v * (2*linear h.val u)) = 2*(P u*linear h.val u) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum,hM.2.1]
        ring
      simp_rw [neg, ← Finset.mul_sum]
      change _ = -2 * _ + _
      ring
    let Smp := Fin m → Z
    let massT (S : Smp) := ∏ i, tprob (S i)
    let E (f : Smp → ℝ) := ∑ S, massT S * f S
    let pop (h : H) := scLoss P A h.val
    have sampleMass : (∑ S, massT S) = 1 := by
      dsimp [massT]
      rw [← Fintype.prod_sum]
      simp [hprob]
    have empMean (h : H) : E (fun S => val S h) = pop h := by
      change (∑ S, (∏ i, tprob (S i))*val S h) = _
      rw [meanVal (fun _ => tprob) (fun _ => hprob),tupleMean]
      simp [pop,← mul_assoc,show (m:ℝ) ≠ 0 by positivity]
    clear meanVal tupleMean commuteKernel jointOne kmean
    have mp (S : Smp) : 0 ≤ massT S := Finset.prod_nonneg fun i _ => pn _
    have monoE {f g : Smp → ℝ} (h : ∀ S, f S ≤ g S) : E f ≤ E g :=
      Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S) (mp S)
    have constE (c : ℝ) : E (fun _ => c) = c := by
      unfold E
      rw [← Finset.sum_mul,show (∑ S : Smp, massT S) = 1 from sampleMass,one_mul]
    have singleBound (h : H) (z : Z) : |single h z| ≤ b^2+2*b := by
      apply (abs_add_le ..).trans
      apply add_le_add
      · rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (dotBound h _ _) _
      · rw [abs_neg, abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left (dotBound h _ _) (by norm_num)
    have bl (S : Smp) : ∀ i h, |loss S i h| ≤ b^2+2*b := fun i h => singleBound h _
    have massSwap (s : Fin m → Bool) (S T : Smp) :
        massT (fun i => if s i then S i else T i) * massT (fun i => if s i then T i else S i) =
          massT S * massT T := by
      simp only [massT,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by cases e : s i <;> simp [e,mul_comm]
    let mix (s : Fin m → Bool) (S T : Smp) : Smp := fun i => if s i then S i else T i
    have swapE (s : Fin m → Bool) (U : Smp → Smp → ℝ) :
        E (fun S => E (fun T => U (mix s S T) (mix s T S))) = E (fun S => E (U S)) := by
      let swap : Smp × Smp → Smp × Smp := fun p => (mix s p.1 p.2,mix s p.2 p.1)
      have inv : Function.Involutive swap := by
        intro p
        apply Prod.ext <;> funext i <;> cases e : s i <;> simp [swap,mix,e]
      let eqv : Smp × Smp ≃ Smp × Smp := ⟨swap,swap,inv,inv⟩
      have e := eqv.sum_comp (fun p => massT p.1 * massT p.2 * U p.1 p.2)
      simp only [Fintype.sum_prod_type] at e
      change (∑ S : Smp, ∑ T : Smp, massT (mix s S T) * massT (mix s T S) *
        U (mix s S T) (mix s T S)) = _ at e
      simp_rw [show ∀ S T, massT (mix s S T) * massT (mix s T S) = massT S * massT T from massSwap s] at e
      simpa only [E, Finset.mul_sum,mul_assoc] using e
    have bv (S : Smp) (h : H) : |val S h| ≤ (1/(m:ℝ))*∑ _ : Fin m, (b^2+2*b) := by
      unfold val
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun i _ => bl S i h)) (by positivity)
    let C := (1/(m:ℝ))*∑ _ : Fin m, (b^2+2*b)
    have symm (d : ℝ) (hd : |d| = 1) :
        E (fun S => ⨆ h : H, d*(pop h-val S h)) ≤ 2*L := by
      let U := fun (S T : Smp) => ⨆ h : H, d*(val T h-val S h)
      have bu (S T : Smp) : BddAbove (Set.range fun h : H => d*(val T h-val S h)) := by
        refine ⟨C+C,Set.forall_mem_range.mpr fun h => (le_abs_self _).trans ?_⟩
        rw [abs_mul,hd,one_mul]
        exact (abs_sub ..).trans (add_le_add (bv T h) (bv S h))
      have ghost (S : Smp) : (⨆ h : H, d*(pop h-val S h)) ≤ E (U S) := by
        apply ciSup_le
        intro h
        have e : E (fun T => d*(val T h-val S h)) = d*(pop h-val S h) := by
          simp only [E,mul_sub,mul_left_comm _ d,Finset.sum_sub_distrib,← Finset.mul_sum,
            ← Finset.sum_mul]
          change d*(∑ T : Smp, massT T * val T h) - d*((∑ T : Smp, massT T)*val S h) = _
          rw [show (∑ T : Smp, massT T) = 1 from sampleMass,one_mul,show (∑ T : Smp, massT T * val T h) = pop h from empMean h]
        rw [← e]
        exact monoE fun T => le_ciSup (bu S T) h
      apply (monoE ghost).trans
      let V := fun (s : Fin m → Bool) (S T : Smp) => U (mix s S T) (mix s T S)
      have flipScore (s : Fin m → Bool) (S T : Smp) (h : H) :
          d*(val (mix s T S) h - val (mix s S T) h) =
          score (fun i h => d*loss T i h) s h + score (fun i h => -d*loss S i h) s h := by
        change d*((1/(m:ℝ))*(∑ i, loss (mix s T S) i h) - (1/(m:ℝ))*(∑ i, loss (mix s S T) i h)) = _
        unfold score
        rw [← mul_sub, mul_left_comm d, ← mul_add, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib, Finset.mul_sum _ _ d]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        cases e : s i <;> simp [mix,sign,e,loss] <;> ring
      have br (c : ℝ) (hc : |c| = 1) (S : Smp) : bd (fun i h => c*loss S i h) :=
        ⟨_,fun i h => by rw [abs_mul,hc,one_mul]; exact bl S i h⟩
      have scaled (c : ℝ) (hc : |c| = 1) (S : Smp) : R (fun i h => c*loss S i h) ≤ L := by
        apply le_trans _ (lossR S)
        simpa using lipR (loss S) _ ⟨_,bl S⟩ (br c hc S) 1 zero_le_one
          (fun i h j => by rw [← mul_sub,abs_mul,hc])
      have nd : |-d| = 1 := by simpa using hd
      have paired (S T : Smp) : (1/2^m:ℝ)*∑ s, V s S T ≤ 2*L := by
        apply le_trans _ (show R (fun i h => d*loss T i h) + R (fun i h => -d*loss S i h) ≤ 2*L by
          linarith only [scaled d hd T,scaled (-d) nd S])
        unfold R
        rw [← mul_add,← Finset.sum_add_distrib]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro s _
        apply ciSup_le
        intro h
        rw [flipScore]
        exact add_le_add (le_ciSup (sb (br d hd T) s) h) (le_ciSup (sb (br (-d) nd S) s) h)
      have commute (f : (Fin m → Bool) → Smp → ℝ) :
          E (fun S => (1/2^m:ℝ)*∑ s, f s S) = (1/2^m:ℝ)*∑ s, E (f s) := by
        simp only [E,mul_left_comm (massT _) (1/2^m:ℝ),← Finset.mul_sum]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      have avg : E (fun S => E (fun T => (1/2^m:ℝ)*∑ s, V s S T)) =
          E (fun S => E (U S)) := by
        simp_rw [commute]
        simp only [V,swapE, Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        field_simp
      rw [← avg,← constE (2*L)]
      apply monoE
      intro S
      rw [← constE (2*L)]
      exact monoE (paired S)
    clear swapE massSwap mix
    have bp (h : H) : |pop h| ≤ C := by
      rw [← show E (fun S => val S h) = pop h from empMean h]
      apply abs_le.mpr
      constructor
      · rw [← constE (-C)]
        exact monoE fun S => (abs_le.mp (bv S h)).1
      · rw [← constE C]
        exact monoE fun S => (abs_le.mp (bv S h)).2
    let dev (d : ℝ) (S : Smp) := ⨆ h : H, d*(pop h-val S h)
    have bdev (d : ℝ) (S : Smp) : BddAbove (Set.range fun h : H => d*(pop h-val S h)) :=
      ⟨|d| *(C+C),Set.forall_mem_range.mpr fun h => (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (bp h) (bv S h))) (abs_nonneg _))⟩
    let D := fun S => dev 1 S + dev (-1) S
    have ED : E D ≤ 4*L := by
      have e : E D = E (dev 1) + E (dev (-1)) := by simp only [E,D,mul_add,Finset.sum_add_distrib]
      rw [e]
      linarith only [show E (dev 1) ≤ 2*L from symm 1 (by norm_num),
        show E (dev (-1)) ≤ 2*L from symm (-1) (by norm_num)]
    let width := 2*(b^2+2*b)
    have replaceLoss (h : H) (S : Smp) (i : Fin m) (t : Z) :
        |val (Function.update S i t) h - val S h| ≤ width / m := by
      have e (j : Fin m) :
          single h (Function.update S i t j) - single h (S j) =
          if j = i then single h t - single h (S i) else 0 := by
        by_cases hj : j = i
        · subst j
          rw [Function.update_self i t S, if_pos rfl]
        · rw [Function.update_of_ne hj t S, if_neg hj, sub_self]
      unfold val
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [e]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, abs_mul, one_div,
        abs_inv, div_eq_inv_mul, abs_one, mul_one, abs_of_nonneg (show 0 ≤ (m : ℝ) by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (abs_sub ..).trans (by dsimp only [width]; linarith only [singleBound h t, singleBound h (S i)])
    have supChange (u v : H → ℝ) (c : ℝ)
        (hu : BddAbove (Set.range u)) (hv : BddAbove (Set.range v))
        (h : ∀ i, |u i - v i| ≤ c) : |(⨆ i, u i) - ⨆ i, v i| ≤ c := by
      have up : (⨆ i, u i) ≤ (⨆ i, v i) + c := ciSup_le fun i => by
        linarith only [(abs_le.mp (h i)).2, le_ciSup hv i]
      have dn : (⨆ i, v i) ≤ (⨆ i, u i) + c := ciSup_le fun i => by
        linarith only [(abs_le.mp (h i)).1, le_ciSup hu i]
      exact abs_le.mpr ⟨by linarith only [dn], by linarith only [up]⟩
    have changeD (S : Smp) (i : Fin m) (z : Z) : |D S - D (Function.update S i z)| ≤ 2*width/m := by
      let T := Function.update S i z
      have step (d : ℝ) (hd : |d| = 1) : |dev d S-dev d T| ≤ width/m := by
        apply supChange _ _ _ (bdev d S) (bdev d T)
        intro h
        rw [← mul_sub,abs_mul,hd,one_mul,sub_sub_sub_cancel_left]
        exact replaceLoss h S i z
      change |dev 1 S + dev (-1) S - (dev 1 T + dev (-1) T)| ≤ _
      rw [show dev 1 S + dev (-1) S - (dev 1 T + dev (-1) T) =
        (dev 1 S-dev 1 T)+(dev (-1) S-dev (-1) T) by ring]
      exact (abs_add_le ..).trans ((add_le_add (step 1 (by simp)) (step (-1) (by simp))).trans_eq (by ring))
    clear supChange replaceLoss symm monoE constE
    haveI : Nonempty X := by
      by_contra he
      haveI : IsEmpty X := not_nonempty_iff.mp (by assumption)
      have h : (∑ z : Z, tprob z) = 0 := Finset.sum_of_isEmpty _
      linarith only [h,hprob]
    have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm
    have wk : 0 < width := by dsimp only [width,b]; positivity
    let t := Real.sqrt (Real.log ((2/δ)^2)/(2*m:ℝ))
    have logpos : 0 < Real.log ((2/δ)^2) := Real.log_pos (one_lt_pow₀
      ((lt_div_iff₀ hδ).mpr (by linarith only [hδ'])) (by decide : (2:ℕ) ≠ 0))
    have tp : 0 < t := Real.sqrt_pos.mpr (div_pos logpos (by positivity))
    have tsq : t^2 = Real.log ((2/δ)^2)/(2*m:ℝ) := Real.sq_sqrt (div_nonneg logpos.le (by positivity))
    let ε := 2*width*t
    let c := 2*width/(m:ℝ)
    have mc := concentration tprob pn hprob m D c ε hmpos (by dsimp only [c]; positivity)
      (by dsimp only [ε]; positivity) changeD
    change E (fun S => if E D+ε ≤ D S then 1 else 0) ≤ _ at mc
    have ex : -2*ε^2/((m:ℝ)*c^2) = -Real.log ((2/δ)^2) := by
      dsimp only [ε,c]
      rw [mul_pow,tsq]
      field_simp
      <;> ring
    rw [ex,Real.exp_neg,Real.exp_log (by positivity)] at mc
    let bad (S : Smp) := E D+ε ≤ D S
    have w0 (d S) : 0 ≤ w d S := by
      unfold w cond kernel
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => Finset.prod_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hM.2.2.1 _ _) (hM.2.2.1 _ _)) (hM.2.2.1 _ _))
    have normPerm (x : ℝ) : (1/(n.factorial : ℝ))*∑ _ : Equiv.Perm I, x = x := by
      simp [I,Fintype.card_perm,← mul_assoc,show (n.factorial : ℝ) ≠ 0 by positivity]
    have w1 (d) : ∑ S, w d S = 1 := by
      simp only [w,← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [cond,← Fintype.prod_sum, kmass,Finset.prod_const_one,normPerm]
    have marginalW (S : Smp) : (∑ d : I → Xbar, (∏ i, P (d i))*w d S) = massT S := by
      simp only [w,mul_left_comm _ (1/(n.factorial:ℝ)), ← Finset.mul_sum]
      have e : (∑ d : I → Xbar, (∏ i, P (d i))*∑ π, cond d π S) =
          ∑ _ : Equiv.Perm I, massT S := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun π _ => joint π S
      rw [e,normPerm]
    have tail : (∑ d : I → Xbar, (∏ i, P (d i))*∑ S, w d S *
        (if bad S then 1 else 0)) ≤ δ^2 := by
      simp_rw [Finset.mul_sum,← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,marginalW]
      change E (fun S => if bad S then 1 else 0) ≤ _ at mc
      have eq : (((2:ℝ)/δ)^2)⁻¹ = δ^2 / 4 := by field_simp; ring
      rw [eq] at mc
      exact mc.trans (by linarith only [sq_nonneg δ])
    let star : H := ⟨fstar,hstar⟩
    let a := 4*L+ε
    have osc (S : Smp) (h : H) : |(pop h-pop star) - (val S h-val S star)| ≤ D S := by
      have plus (h : H) : pop h-val S h ≤ dev 1 S := by simpa [dev] using le_ciSup (bdev 1 S) h
      have minus (h : H) : -(pop h-val S h) ≤ dev (-1) S := by
        simpa [dev] using le_ciSup (bdev (-1) S) h
      dsimp only [D]
      exact abs_le.mpr ⟨by linarith only [plus star,minus h], by linarith only [plus h,minus star]⟩
    have B0 : 0 ≤ C := (abs_nonneg _).trans (bp star)
    have comp0 : 0 ≤ comp := by
      let l : Fin k := ⟨0,by omega⟩
      let z : Fin m → X := fun _ => Classical.arbitrary X
      let u := fun (i : Fin m) (h : H) => enc (z i) h l
      have base := lipR u (fun _ _ => 0) ⟨κ,fun i h => hF _ h.2 _ _⟩
        ⟨0,by simp⟩ 1 zero_le_one (by simp)
      have nn : 0 ≤ R u := by simpa [score,R] using base
      exact add_nonneg (nn.trans (er l z)) (nn.trans (er l z))
    have ha : 0 ≤ a := by dsimp only [a,L,ε]; positivity
    have centeredMean (d : I → Xbar) (h : H) :
        empLoss A d h.val - empLoss A d fstar = ∑ S, w d S * (val S h - val S star) := by
      rw [condMean d h, show empLoss A d fstar = _ from condMean d star]
      simp only [mul_sub,Finset.sum_sub_distrib]
    have centeredGood (S : Smp) (hs : ¬bad S) (h : H) :
        |(pop h-pop star) - (val S h-val S star)| ≤ a := by
      apply (osc S h).trans
      exact (le_of_lt (lt_of_not_ge hs)).trans (add_le_add ED (le_refl ε))
    have centeredAll (S : Smp) (h : H) : |(pop h-pop star) - (val S h-val S star)| ≤ 4*C := by
      apply (abs_sub (pop h-pop star) (val S h-val S star)).trans
      have hp := (abs_sub (pop h) (pop star)).trans (add_le_add (bp h) (bp star))
      have hv : |val S h-val S star| ≤ C+C :=
        (abs_sub (val S h) (val S star)).trans (add_le_add (bv S h) (bv S star))
      exact (add_le_add hp hv).trans_eq (by ring)
    have fourC : 0 ≤ 4*C := mul_nonneg (by norm_num) B0
    have eventBound := transfer (Z := Smp) w bad w0 w1 (fun S h => val S h - val S star)
      (fun h => pop h - pop star) a (4*C) ha fourC centeredMean centeredGood centeredAll tail
    have Ceq : C = b^2+2*b := by
      simp only [C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← mul_assoc,one_div,inv_mul_cancel₀ hmpos.ne',one_mul]
    let t0 := Real.sqrt (Real.log (2/δ)/(n:ℝ))
    have npos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    have log0 : 0 ≤ Real.log (2/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith only [hδ']))
    have t0sq : t0^2 = Real.log (2/δ)/(n:ℝ) := Real.sq_sqrt (by positivity)
    have rt : t ≤ 2*t0 := by
      have mn : (n:ℝ) ≤ 4*m := by exact_mod_cast (show n ≤ 4*m by dsimp [m]; omega)
      have e : t^2 ≤ 4*t0^2 := by
        rw [tsq,t0sq,Real.log_pow]
        field_simp
        linarith only [mul_le_mul_of_nonneg_right mn log0]
      have t0p : 0 ≤ t0 := Real.sqrt_nonneg _
      exact le_of_sq_le_sq (by linarith only [e]) (by positivity)
    apply eventBound.trans
    unfold datasetProb
    refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun i _ => hM.1 (d i))
    split_ifs with hg hh hh
    · rfl
    · exfalso
      apply hh
      intro f hf he
      have q := (abs_le.mp (hg (⟨f,hf⟩ : H))).2
      change scLoss P A f - scLoss P A fstar - (empLoss A d f - empLoss A d fstar) ≤ a+δ*(4*C) at q
      have eps : ε ≤ 4*width*t0 := by
        dsimp [ε]
        linarith only [mul_le_mul_of_nonneg_left rt wk.le]
      rw [Ceq] at q
      dsimp only [a,L,comp] at q
      dsimp only [width,b] at eps q
      change _ ≤ _ + _ + _*(t0+δ)
      have rad0 : 0 ≤ rademacher F m := by dsimp only [comp] at comp0; linarith only [comp0]
      dsimp only [m] at q rad0
      linarith only [q, he fstar hstar,eps,
        show 0 ≤ (k:ℝ)^2*κ^3*rademacher F (n/2) by positivity,
        show 0 ≤ (k:ℝ)*κ*rademacher F (n/2) by positivity,
        show 0 ≤ (k:ℝ)^2*κ^4*t0 by positivity,
        show 0 ≤ (k:ℝ)*κ^2*t0 by positivity,
        show 0 ≤ (k:ℝ)^2*κ^4*δ by positivity,
        show 0 ≤ (k:ℝ)*κ^2*δ by positivity]
    · norm_num
    · rfl

end SpectralContrastive
