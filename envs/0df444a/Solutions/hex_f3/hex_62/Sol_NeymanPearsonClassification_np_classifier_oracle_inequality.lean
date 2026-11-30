-- Prove2me | solution 1 for NeymanPearsonClassification.np_classifier_oracle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:11:19.407911+00:00
-- url     : https://prove2.me/submissions/abda9d7d-8069-4d9c-aa06-81e13fa08014

import Mathlib
import Definitions.hex_71.hex_7d.Def_NeymanPearsonClassification_Basic

open MeasureTheory ProbabilityTheory

namespace NeymanPearsonClassification

theorem _root_.solution {d M : ℕ} (hM : 2 ≤ M)
    (h : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (hh : IsBaseFamily h)
    (Pm Pp : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure Pm] [IsProbabilityMeasure Pp]
    (φ : ℝ → ℝ) (hφ : IsConvexSurrogate φ) (L : ℝ) (hL : 0 < L) (hLip : LipschitzOnWith (Real.toNNReal L) φ (Set.Icc (-1) 1))
    (δ α : ℝ) (hδ : δ ∈ Set.Ioo 0 1) (hα : α ∈ Set.Ioo 0 1)
    (hA1 : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (Hphi h Pm φ (ε * α)).Nonempty)
    {nm np : ℕ} (hnm1 : 1 ≤ nm) (hnp : 1 ≤ np)
    (hnm : nZero (kappa L M δ) (epsBar h Pm φ α) α ≤ nm)
    {Omega : Type*} [MeasurableSpace Omega] (μ : Measure Omega) [IsProbabilityMeasure μ]
    (Xm : Fin nm → Omega → EuclideanSpace ℝ (Fin d)) (Xp : Fin np → Omega → EuclideanSpace ℝ (Fin d))
    (hXm : ∀ i, Measurable (Xm i)) (hXp : ∀ i, Measurable (Xp i))
    (hXmind : iIndepFun Xm μ) (hXpind : iIndepFun Xp μ)
    (hXmlaw : ∀ i, μ.map (Xm i) = Pm) (hXplaw : ∀ i, μ.map (Xp i) = Pp) :
    μ {ω | ¬ ∀ f, IsNPClassifier h φ α (kappa L M δ) Finset.univ (fun i => Xm i ω)
        Finset.univ (fun i => Xp i ω) f →
      (typeI Pm f ≤ phiTypeI Pm φ f ∧ phiTypeI Pm φ f ≤ α) ∧
      phiTypeII Pp φ f - minPhiTypeII h Pm Pp φ α ≤
        4 * φ 1 * kappa L M δ / ((1 - epsBar h Pm φ α) * α * Real.sqrt nm) +
          2 * kappa L M δ / Real.sqrt np} ≤ ENNReal.ofReal (2 * δ) := by
  classical
  have deviation {n : ℕ} (hn : 1 ≤ n) (P : Measure (EuclideanSpace ℝ (Fin d))) [instP : IsProbabilityMeasure P]
    (φ : ℝ → ℝ) (hLip : LipschitzOnWith (Real.toNNReal L) φ (Set.Icc (-1) 1))
    (X : Fin n → Omega → EuclideanSpace ℝ (Fin d)) (hXm : ∀ i, Measurable (X i))
    (hXind : iIndepFun X μ) (hXlaw : ∀ i, μ.map (X i) = P) :
    μ {ω | ¬ ∀ lam ∈ stdSimplex ℝ (Fin M),
      |(∑ i, φ (convComb h lam (X i ω))) / n - ∫ x, φ (convComb h lam x) ∂P| ≤
        4 * Real.sqrt 2 * L / Real.sqrt n * Real.sqrt (Real.log (2 * M / δ))} ≤
      ENNReal.ofReal δ := by
    clear hnm hA1 hXpind hXmind hXmlaw hXplaw hXp hφ hα hnm1 hnp
    classical
    have vertices (l : Fin M → ℝ) (hl : l ∈ stdSimplex ℝ (Fin M))
        (a : Fin M → ℝ) (B : ℝ) (hb : ∀ j, |a j| ≤ B) :
        |∑ j, l j * a j| ≤ B := by
      calc
        _ ≤ ∑ j, |l j * a j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, l j * B := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (hl.1 j)]
          exact mul_le_mul_of_nonneg_left (hb j) (hl.1 j)
        _ = B := by rw [← Finset.sum_mul, hl.2, one_mul]
    have signs (l : Fin M → ℝ) (hl : l ∈ stdSimplex ℝ (Fin M))
        (z : Fin n → ℝ) (ω : Omega) (B : ℝ)
        (hb : ∀ j, |∑ i, z i * h j (X i ω)| ≤ B) :
        |∑ i, z i * convComb h l (X i ω)| ≤ B := by
      simp only [convComb, Finset.mul_sum]
      rw [Finset.sum_comm]
      convert vertices l hl (fun j => ∑ i, z i * h j (X i ω)) B hb using 1
      simp only [Finset.mul_sum, mul_left_comm]
    have expPair (a b c d : ℝ) (hm : max a b ≤ max c d)
        (hs : a + b ≤ c + d) :
        Real.exp a + Real.exp b ≤ Real.exp c + Real.exp d := by
      have ordered (u v p q : ℝ) (hu : u ≤ p) (hv : v ≤ p)
          (hsum : u + v ≤ p + q) :
          Real.exp u + Real.exp v ≤ Real.exp p + Real.exp q := by
        have hprod := Real.exp_le_exp.mpr hsum
        rw [Real.exp_add, Real.exp_add] at hprod
        have hpos := mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hu))
          (sub_nonneg.mpr (Real.exp_le_exp.mpr hv))
        apply le_of_mul_le_mul_left _ (Real.exp_pos p)
        nlinarith
      rcases le_total d c with hdc | hcd
      · rw [max_eq_left hdc, max_le_iff] at hm
        exact ordered a b c d hm.1 hm.2 hs
      · rw [max_eq_right hcd, max_le_iff] at hm
        simpa only [add_comm (Real.exp d)] using
          ordered a b d c hm.1 hm.2 (by linarith)
    have contractCoordinate {ι : Type} (S : Finset ι) (hne : S.Nonempty)
        (u x f : ι → ℝ) (habs : ∀ i ∈ S, |f i| ≤ |x i|)
        (hdiff : ∀ i ∈ S, ∀ j ∈ S, |f i - f j| ≤ |x i - x j|) :
        Real.exp (S.sup' hne (fun i => u i + f i)) +
          Real.exp (S.sup' hne (fun i => u i - f i)) ≤
        Real.exp (S.sup' hne (fun i => u i + x i)) +
          Real.exp (S.sup' hne (fun i => u i - x i)) := by
      obtain ⟨i, hi, ei⟩ := S.exists_mem_eq_sup' hne (fun i => u i + f i)
      obtain ⟨j, hj, ej⟩ := S.exists_mem_eq_sup' hne (fun i => u i - f i)
      rw [ei, ej]
      have hp (k) (hk : k ∈ S) := Finset.le_sup' (fun t => u t + x t) hk
      have hm (k) (hk : k ∈ S) := Finset.le_sup' (fun t => u t - x t) hk
      apply expPair
      · apply max_le
        · have ha := (abs_le.mp (habs i hi)).2
          rcases le_total 0 (x i) with hx | hx
          · rw [abs_of_nonneg hx] at ha
            exact (by linarith [hp i hi] : _ ≤ S.sup' hne (fun t => u t + x t)).trans (le_max_left ..)
          · rw [abs_of_nonpos hx] at ha
            exact (by linarith [hm i hi] : _ ≤ S.sup' hne (fun t => u t - x t)).trans (le_max_right ..)
        · have ha := (abs_le.mp (habs j hj)).1
          rcases le_total 0 (x j) with hx | hx
          · rw [abs_of_nonneg hx] at ha
            exact (by linarith [hp j hj] : _ ≤ S.sup' hne (fun t => u t + x t)).trans (le_max_left ..)
          · rw [abs_of_nonpos hx] at ha
            exact (by linarith [hm j hj] : _ ≤ S.sup' hne (fun t => u t - x t)).trans (le_max_right ..)
      · have ha := (abs_le.mp (hdiff i hi j hj)).2
        rcases le_total (x j) (x i) with hx | hx
        · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at ha
          linarith [hp i hi, hm j hj]
        · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at ha
          linarith [hp j hj, hm i hi]
    have contractList {ι : Type} (S : Finset ι) (hne : S.Nonempty)
        (rows : List ((ι → ℝ) × (ι → ℝ)))
        (hyp : ∀ r ∈ rows, (∀ i ∈ S, |r.1 i| ≤ |r.2 i|) ∧
          ∀ i ∈ S, ∀ j ∈ S, |r.1 i - r.1 j| ≤ |r.2 i - r.2 j|) :
        let E := fun u : ι → ℝ => Real.exp (S.sup' hne u)
        let step := fun (K : (ι → ℝ) → ℝ) (v u : ι → ℝ) => K (u + v) + K (u - v)
        ∀ u, (rows.map Prod.fst).foldl step E u ≤ (rows.map Prod.snd).foldl step E u := by
      dsimp only
      let step := fun (K : (ι → ℝ) → ℝ) (v u : ι → ℝ) => K (u + v) + K (u - v)
      let Good := fun (K : (ι → ℝ) → ℝ) => ∀ (u f x : ι → ℝ),
        (∀ i ∈ S, |f i| ≤ |x i|) →
        (∀ i ∈ S, ∀ j ∈ S, |f i - f j| ≤ |x i - x j|) →
        step K f u ≤ step K x u
      have stable (K) (hk : Good K) (v : ι → ℝ) : Good (step K v) := by
        intro u f x ha hd
        have p := hk (u + v) f x ha hd
        have m := hk (u - v) f x ha hd
        dsimp [step] at p m ⊢
        simp only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] at p m ⊢
        linarith
      have iter (rs : List ((ι → ℝ) × (ι → ℝ))) (A B : (ι → ℝ) → ℝ)
          (hab : ∀ u, A u ≤ B u) (hg : Good B)
          (hr : ∀ r ∈ rs, (∀ i ∈ S, |r.1 i| ≤ |r.2 i|) ∧
            ∀ i ∈ S, ∀ j ∈ S, |r.1 i - r.1 j| ≤ |r.2 i - r.2 j|) :
          ∀ u, (rs.map Prod.fst).foldl step A u ≤ (rs.map Prod.snd).foldl step B u := by
        induction rs generalizing A B with
        | nil => exact hab
        | cons r rs ih =>
          apply ih
          · intro u
            exact (add_le_add (hab _) (hab _)).trans
              (hg u r.1 r.2 (hr r (List.mem_cons_self ..)).1 (hr r (List.mem_cons_self ..)).2)
          · exact stable B hg r.2
          · exact fun t ht => hr t (List.mem_cons_of_mem _ ht)
      apply iter rows _ _ (fun _ => le_rfl) _ hyp
      intro u f x ha hd
      exact contractCoordinate S hne u x f ha hd
    have cubeSum {ι : Type} (m : ℕ) (v : Fin m → ι → ℝ) (K : (ι → ℝ) → ℝ) (u : ι → ℝ) :
        (List.ofFn v).foldl (fun G z w => G (w + z) + G (w-z)) K u =
          ∑ b : Fin m → Bool, K (u + ∑ i, if b i then v i else -v i) := by
      induction m generalizing K with
      | zero => simp
      | succ m ih =>
        rw [List.ofFn_succ, List.foldl_cons, ih, ← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp]
        rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro b _
        simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
          if_true, Bool.false_eq_true, if_false]
        simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
    have sampleLaw : MeasurePreserving (fun ω i => X i ω) μ
        (Measure.pi (fun _ : Fin n => P)) := by
      refine ⟨measurable_pi_iff.mpr hXm, ?_⟩
      rw [hXind.map_fun_eq_pi_map (fun i => (hXm i).aemeasurable)]
      simp only [hXlaw]
    let A := EuclideanSpace ℝ (Fin d)
    let Q := Measure.pi (fun _ : Fin n => P)
    let pairs := Measure.pi (fun _ : Fin n => P.prod P)
    let zip := fun (p : (Fin n → A) × (Fin n → A)) (i : Fin n) => (p.1 i, p.2 i)
    have zipLaw : MeasurePreserving zip (Q.prod Q) pairs := by
      have hm : Measurable zip := measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      refine ⟨hm, Eq.symm (Measure.pi_eq_generateFrom
        (fun _ => generateFrom_prod) (fun _ => isPiSystem_prod)
        (fun _ => P.toFiniteSpanningSetsIn.prod P.toFiniteSpanningSetsIn) ?_)⟩
      intro sets hs
      choose U hU V hV he using hs
      have hU' (i) : MeasurableSet (U i) := hU i
      have hV' (i) : MeasurableSet (V i) := hV i
      have he' (i) : sets i = U i ×ˢ V i := (he i).symm
      rw [Measure.map_apply hm (MeasurableSet.univ_pi fun i => he' i ▸ (hU' i).prod (hV' i))]
      have heq : zip ⁻¹' (Set.univ.pi sets) = (Set.univ.pi U) ×ˢ (Set.univ.pi V) := by
        ext p
        simp [zip, Set.mem_pi, he', forall_and]
      rw [heq, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
      simp only [he', Measure.prod_prod, Finset.prod_mul_distrib]
    let swapAt (b : Fin n → Bool) (i : Fin n)
        (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      if b i then p.swap else p
    have swapLaw (b : Fin n → Bool) :
        MeasurePreserving (fun a i => swapAt b i (a i))
          (Measure.pi (fun _ : Fin n => P.prod P)) (Measure.pi (fun _ : Fin n => P.prod P)) := by
      apply measurePreserving_pi (fun _ : Fin n => P.prod P) (fun _ : Fin n => P.prod P) (f := swapAt b)
      intro i
      cases hi : b i
      · simp only [swapAt, hi, Bool.false_eq_true, if_false]
        exact ⟨measurable_id, Measure.map_id⟩
      · simpa [swapAt, hi] using (Measure.measurePreserving_swap (μ := P) (ν := P))
    have linearMGF {ι : Type} (S : Finset ι) (hne : S.Nonempty)
        (rows : List (ι → ℝ)) (c : ℝ) (hc : ∀ v ∈ rows, ∀ i ∈ S, |v i| ≤ c) :
        let E := fun u : ι → ℝ => Real.exp (S.sup' hne u)
        let step := fun (K : (ι → ℝ) → ℝ) (v u : ι → ℝ) => K (u + v) + K (u - v)
        ∀ u, rows.foldl step E u ≤
          (2 * Real.exp (c^2/2))^rows.length * ∑ i ∈ S, Real.exp (u i) := by
      let C := 2 * Real.exp (c^2/2)
      let step := fun (K : (ι → ℝ) → ℝ) (v u : ι → ℝ) => K (u + v) + K (u - v)
      have bound (rs : List (ι → ℝ)) (K : (ι → ℝ) → ℝ) (a : ℝ) (ha : 0 ≤ a)
          (hk : ∀ u, K u ≤ a * ∑ i ∈ S, Real.exp (u i))
          (hr : ∀ v ∈ rs, ∀ i ∈ S, |v i| ≤ c) :
          ∀ u, rs.foldl step K u ≤ (a * C^rs.length) * ∑ i ∈ S, Real.exp (u i) := by
        induction rs generalizing K a with
        | nil => simpa using hk
        | cons v rs ih =>
          intro u
          have hC : 0 ≤ C := by dsimp [C]; positivity
          have hnext (w) : step K v w ≤ (a*C) * ∑ i ∈ S, Real.exp (w i) := by
            apply (add_le_add (hk (w+v)) (hk (w-v))).trans
            rw [← mul_add, mul_assoc, ← Finset.sum_add_distrib]
            apply mul_le_mul_of_nonneg_left _ ha
            rw [Finset.mul_sum] 
            apply Finset.sum_le_sum
            intro i hi
            have hb := hr v (List.mem_cons_self ..) i hi
            have hs : (v i)^2 ≤ c^2 := by
              have := abs_le.mp hb
              nlinarith [mul_nonneg (sub_nonneg.mpr this.2) (show 0 ≤ c + v i by linarith [this.1])]
            have he := (Real.cosh_le_exp_half_sq (v i)).trans
              (Real.exp_le_exp.mpr (by linarith : (v i)^2/2 ≤ c^2/2))
            rw [Real.cosh_eq] at he
            simp only [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg, Real.exp_add]
            dsimp [C]
            nlinarith [mul_nonneg (Real.exp_pos (w i)).le
              (show 0 ≤ 2 * Real.exp (c^2/2) - (Real.exp (v i) + Real.exp (-v i)) by linarith)]
          simpa [List.length_cons, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
            ih (step K v) (a*C) (mul_nonneg ha hC) hnext
              (fun t ht => hr t (List.mem_cons_of_mem _ ht)) u
      dsimp only
      intro u
      simpa only [one_mul] using bound rows (fun w => Real.exp (S.sup' hne w)) 1 zero_le_one
          (fun w => by
            obtain ⟨i,hi,he⟩ := S.exists_mem_eq_sup' hne w
            rw [he, one_mul]
            exact Finset.single_le_sum (fun j _ => (Real.exp_pos (w j)).le) hi) hc u
    have vertexFold {ι : Type} (S : Finset ι) (hs : S.Nonempty)
        (l : ι → Fin M → ℝ) (hl : ∀ j ∈ S, l j ∈ stdSimplex ℝ (Fin M))
        (rows : List (Fin M → ℝ)) (c : ℝ) (hc : ∀ v ∈ rows, ∀ j, |v j| ≤ c) :
        let mix := fun (v : Fin M → ℝ) (i : ι) => ∑ j, l i j * v j
        let E := fun u : ι → ℝ => Real.exp (S.sup' hs u)
        let step := fun (K : (ι → ℝ) → ℝ) (v u : ι → ℝ) => K (u + v) + K (u - v)
        (rows.map mix).foldl step E 0 ≤ (2 * Real.exp (c^2/2))^rows.length * M := by
      let mix := fun (v : Fin M → ℝ) (i : ι) => ∑ j, l i j * v j
      let B : Finset (Fin M) := Finset.univ
      have hB : B.Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
      let step {α : Type} := fun (K : (α → ℝ) → ℝ) (v u : α → ℝ) => K (u + v) + K (u - v)
      have compare (rs : List (Fin M → ℝ)) (A : (ι → ℝ) → ℝ) (G : (Fin M → ℝ) → ℝ)
          (ha : ∀ v, A (mix v) ≤ G v) :
          ∀ v, (rs.map mix).foldl step A (mix v) ≤ rs.foldl step G v := by
        induction rs generalizing A G with
        | nil => exact ha
        | cons t ts ih =>
          apply ih
          intro v
          have ep : mix v + mix t = mix (v+t) := by
            ext i
            simp [mix, mul_add, Finset.sum_add_distrib]
          have em : mix v - mix t = mix (v-t) := by
            ext i
            simp [mix, mul_sub, Finset.sum_sub_distrib]
          dsimp only [step]
          rw [ep, em]
          exact add_le_add (ha _) (ha _)
      have hd (v : Fin M → ℝ) : Real.exp (S.sup' hs (mix v)) ≤ Real.exp (B.sup' hB v) := by
        apply Real.exp_le_exp.mpr
        apply Finset.sup'_le
        intro i hi
        calc
          _ ≤ ∑ j, l i j * B.sup' hB v := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ j)) ((hl i hi).1 j)
          _ = _ := by rw [← Finset.sum_mul, (hl i hi).2, one_mul]
      have hb := (compare rows (fun u => Real.exp (S.sup' hs u)) (fun u => Real.exp (B.sup' hB u)) hd 0).trans
        (linearMGF B hB rows c (fun v hv j _ => hc v hv j) 0)
      have hzero : mix 0 = 0 := by ext; simp [mix]
      rw [hzero] at hb
      simpa [B, step, mix] using hb
    have ghostJensen {α ι : Type} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
        (S : Finset ι) (hne : S.Nonempty) (D : ι → α → ℝ)
        (hd : ∀ j ∈ S, Integrable (D j) Q)
        (he : ∀ j ∈ S, Integrable (Real.exp ∘ D j) Q)
        (hm : Integrable (fun y => Real.exp (S.sup' hne (fun j => D j y))) Q) :
        Real.exp (S.sup' hne (fun j => ∫ y, D j y ∂Q)) ≤
          ∫ y, Real.exp (S.sup' hne (fun j => D j y)) ∂Q := by
      obtain ⟨i,hi,ei⟩ := S.exists_mem_eq_sup' hne (fun j => ∫ y, D j y ∂Q)
      rw [ei]
      refine (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun _ => Set.mem_univ _) (hd i hi) (he i hi)).trans ?_
      exact integral_mono (he i hi) hm fun y => Real.exp_le_exp.mpr
        (Finset.le_sup' (fun j => D j y) hi)
    have splitGhost {ι : Type} (S : Finset ι) (hne : S.Nonempty) (v w : ι → ℝ) :
        Real.exp (S.sup' hne (fun i => v i - w i)) ≤
          (Real.exp (S.sup' hne (fun i => 2 * v i)) +
           Real.exp (S.sup' hne (fun i => -2 * w i))) / 2 := by
      obtain ⟨i,hi,ei⟩ := S.exists_mem_eq_sup' hne (fun i => v i - w i)
      rw [ei, sub_eq_add_neg, Real.exp_add]
      have p := Real.exp_le_exp.mpr (Finset.le_sup' (fun j => 2 * v j) hi)
      have m := Real.exp_le_exp.mpr (Finset.le_sup' (fun j => -2 * w j) hi)
      rw [show 2 * v i = v i + v i by ring, Real.exp_add] at p
      rw [show -2 * w i = -w i + -w i by ring, Real.exp_add] at m
      nlinarith [sq_nonneg (Real.exp (v i) - Real.exp (-w i))]
    let Λ := ↥(stdSimplex ℝ (Fin M))
    let loss (l : Λ) (x : EuclideanSpace ℝ (Fin d)) := φ (convComb h l.val x)
    have hrange (l : Λ) (x) : convComb h l.val x ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (vertices l.val l.property _ 1 fun j => abs_le.mpr ((hh j).2 x))
    have signedLossBound {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ)
        (samples : List (EuclideanSpace ℝ (Fin d))) (a : ℝ) :
        let E := fun u : ι → ℝ => Real.exp (S.sup' hs u)
        let step := fun (K : (ι → ℝ) → ℝ) (v u : ι → ℝ) => K (u + v) + K (u - v)
        (samples.map (fun x i => a * (loss (l i) x - φ 0))).foldl step E 0 ≤
          (2 * Real.exp ((|a| * L)^2/2))^samples.length * M := by
      let c := |a| * L
      have hc : 0 ≤ c := mul_nonneg (abs_nonneg _) hL.le
      let f := fun x i => a * (loss (l i) x - φ 0)
      let v := fun x (j : Fin M) => c * h j x
      let mix := fun (z : Fin M → ℝ) (i : ι) => ∑ j, (l i).val j * z j
      have eqmix (x i) : mix (v x) i = c * convComb h (l i).val x := by
        simp [mix, v, convComb, Finset.mul_sum, mul_left_comm]
      have lip {u t : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
          |φ u - φ t| ≤ L * |u - t| := by
        simpa only [Real.dist_eq, Real.coe_toNNReal _ hL.le] using hLip.dist_le_mul u hu t ht
      let rows := samples.map (fun x => (f x, mix (v x)))
      have hcon := contractList S hs rows (by
        intro r hr
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
        constructor
        · intro i _
          change |a * (loss (l i) x - φ 0)| ≤ |mix (v x) i|
          rw [eqmix, abs_mul, abs_mul, abs_of_nonneg hc]
          simpa [c, loss, mul_assoc] using mul_le_mul_of_nonneg_left
            (lip (hrange (l i) x) (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)) (abs_nonneg a)
        · intro i _ j _
          change |f x i - f x j| ≤ |mix (v x) i - mix (v x) j|
          dsimp only [f]
          rw [← mul_sub, sub_sub_sub_cancel_right, eqmix, eqmix, ← mul_sub, abs_mul, abs_mul,
            abs_of_nonneg hc]
          simpa [c, loss, mul_assoc] using mul_le_mul_of_nonneg_left
            (lip (hrange (l i) x) (hrange (l j) x)) (abs_nonneg a)) 0
      have hlin := vertexFold S hs (fun i => (l i).val) (fun i _ => (l i).property)
        (samples.map v) c (by
          intro z hz j
          obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
          change |c * h j x| ≤ c
          rw [abs_mul, abs_of_nonneg hc]
          simpa using mul_le_mul_of_nonneg_left (abs_le.mpr ((hh j).2 x)) hc)
      simp only [rows, List.map_map, Function.comp_def] at hcon
      simp only [List.map_map, Function.comp_def, List.length_map] at hlin
      exact hcon.trans hlin
    let sig (b : Fin n → Bool) (i : Fin n) : ℝ := if b i then 1 else -1
    let signed {ι : Type} (l : ι → Λ) (a : ℝ) (x : Fin n → A) (b : Fin n → Bool) (j : ι) :=
      ∑ i, sig b i * (a * (loss (l j) (x i) - φ 0))
    have signedSum {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ)
        (x : Fin n → A) : (∑ b, Real.exp (S.sup' hs (signed l a x b))) ≤
          (2 * Real.exp ((|a| * L)^2/2))^n * M := by
      let v := fun (i : Fin n) (j : ι) => a * (loss (l j) (x i) - φ 0)
      have hb := signedLossBound S hs l (List.ofFn x) a
      simp only [List.map_ofFn, List.length_ofFn] at hb
      rw [cubeSum] at hb
      apply le_trans (le_of_eq ?_) hb
      apply Finset.sum_congr rfl
      intro b _
      congr 2
      ext j
      simp only [signed, Pi.zero_apply, Pi.add_apply, Finset.sum_apply, zero_add]
      apply Finset.sum_congr rfl
      intro i _
      cases hi : b i <;> simp [sig, hi, Function.comp_def]
    let diff {ι : Type} (l : ι → Λ) (a : ℝ) (p : Fin n → A × A) (j : ι) :=
      ∑ i, a * (loss (l j) (p i).1 - loss (l j) (p i).2)
    have diffSum {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ)
        (p : Fin n → A × A) :
        (∑ b : Fin n → Bool, Real.exp (S.sup' hs (diff l a (fun i => swapAt b i (p i))))) ≤
          (2 * Real.exp ((|2*a| * L)^2/2))^n * M := by
      let x := fun i => (p i).2
      let y := fun i => (p i).1
      have hpair (b : Fin n → Bool) : diff l a (fun i => swapAt b i (p i)) =
          fun j => signed l a x b j - signed l a y b j := by
        ext j
        dsimp only [diff, signed]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        cases hb : b i <;> simp [swapAt, sig, hb, x, y] <;> ring
      have hscale (t : ℝ) (z : Fin n → A) (b : Fin n → Bool) :
          (fun j => t * signed l a z b j) = signed l (t*a) z b := by
        ext j
        simp only [signed, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp_rw [hpair]
      apply le_trans (Finset.sum_le_sum fun b _ => splitGhost S hs (signed l a x b) (signed l a y b)) ?_
      simp_rw [hscale]
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      have hp := signedSum S hs l (2*a) x
      have hm := signedSum S hs l (-2*a) y
      rw [neg_mul, abs_neg] at hm
      rw [neg_mul]
      linarith
    have hmeas (l : Λ) : Measurable (loss l) := by
      have hm : Measurable (convComb h l.val) :=
        Finset.measurable_sum _ fun j _ => (hh j).1.const_mul _
      exact hLip.continuousOn.restrict.measurable.comp (hm.subtype_mk (h := hrange l))
    have hcont (x) : Continuous (fun l : Λ => loss l x) := by
      apply hLip.continuousOn.comp_continuous _ (fun l => hrange l x)
      unfold convComb
      exact continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_subtype_val).mul continuous_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hLip.continuousOn
    have transport {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
        {m : Measure α} {v : Measure β} {f : α → β} (hf : MeasurePreserving f m v)
        (g : β → ℝ) (hg : Measurable g) : ∫ x, g (f x) ∂m = ∫ y, g y ∂v := by
      rw [← hf.map_eq, integral_map hf.aemeasurable hg.aestronglyMeasurable]
    have lossInt (l : Λ) : Integrable (loss l) P :=
      Integrable.of_bound (hmeas l).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun x => hC _ (hrange l x))
    have dmeas {ι : Type} (l : ι → Λ) (a : ℝ) (j : ι) :
        Measurable (fun p => diff l a p j) := Finset.measurable_sum _ fun i _ =>
          (((hmeas (l j)).comp (measurable_fst.comp (measurable_pi_apply i))).sub
            ((hmeas (l j)).comp (measurable_snd.comp (measurable_pi_apply i)))).const_mul _
    let bound := fun a : ℝ => n * (|a| *(C+C))
    have dbound {ι : Type} (l : ι → Λ) (a : ℝ) (p) (j) : |diff l a p j| ≤ bound a := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : Fin n, |a| * (C+C) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (abs_sub _ _).trans (add_le_add (hC _ (hrange _ _)) (hC _ (hrange _ _)))
        _ = _ := by simp [bound]
    let H {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ) (p) :=
      Real.exp (S.sup' hs (diff l a p))
    have Hmeas {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ) :
        Measurable (H S hs l a) := by
      apply Real.continuous_exp.measurable.comp
      have eq : (fun p => S.sup' hs (diff l a p)) = S.sup' hs (fun j p => diff l a p j) := by
        ext p
        rw [Finset.sup'_apply]
      rw [eq]
      exact Finset.measurable_sup' hs fun j _ => dmeas l a j
    have Hint {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ)
        {α : Type} [MeasurableSpace α] (m : Measure α) [IsFiniteMeasure m]
        (p : α → Fin n → A × A) (hp : Measurable p) :
        Integrable (fun x => H S hs l a (p x)) m := by
      apply Integrable.of_bound ((Hmeas S hs l a).comp hp).aestronglyMeasurable (Real.exp (bound a))
      apply Filter.Eventually.of_forall
      intro x
      change |Real.exp _| ≤ _
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      exact Finset.sup'_le hs _ fun j _ => (le_abs_self _).trans (dbound l a (p x) j)
    have pairMoment {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ) :
        (2:ℝ)^n * (∫ p, H S hs l a p ∂pairs) ≤ (2 * Real.exp ((|2*a| * L)^2/2))^n * M := by
      let F := fun (b : Fin n → Bool) (p : Fin n → A × A) => H S hs l a (fun i => swapAt b i (p i))
      have heq (b) : ∫ p, F b p ∂pairs = ∫ p, H S hs l a p ∂pairs :=
        transport (swapLaw b) _ (Hmeas S hs l a)
      have hi (b) : Integrable (F b) pairs := Hint S hs l a _ _ (swapLaw b).measurable
      calc
        _ = ∑ b, ∫ p, F b p ∂pairs := by simp [heq]
        _ = ∫ p, ∑ b, F b p ∂pairs := (integral_finsetSum _ fun b _ => hi b).symm
        _ ≤ ∫ _ : Fin n → A × A, ((2 * Real.exp ((|2*a| * L)^2/2))^n * M) ∂pairs :=
          integral_mono (integrable_finsetSum _ fun b _ => hi b) (integrable_const _)
            (fun p => diffSum S hs l a p)
        _ = _ := by
          rw [integral_const]
          simp [pairs, Measure.real]
    let center {ι : Type} (l : ι → Λ) (a : ℝ) (x : Fin n → A) (j : ι) :=
      a * ((∑ i, loss (l j) (x i)) - n * ∫ z, loss (l j) z ∂P)
    let G {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ) (x : Fin n → A) :=
      Real.exp (S.sup' hs (center l a x))
    have Gmeas {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ) :
        Measurable (G S hs l a) := by
      apply Real.continuous_exp.measurable.comp
      have he : (fun x => S.sup' hs (center l a x)) = S.sup' hs (fun j x => center l a x j) := by
        ext x
        rw [Finset.sup'_apply]
      rw [he]
      exact Finset.measurable_sup' hs fun j _ =>
        ((Finset.measurable_sum _ fun i _ => (hmeas (l j)).comp (measurable_pi_apply i)).sub
          measurable_const).const_mul _
    have empMoment {ι : Type} (S : Finset ι) (hs : S.Nonempty) (l : ι → Λ) (a : ℝ) :
        Integrable (G S hs l a) Q ∧
        (∫ x, G S hs l a x ∂Q) ≤ Real.exp (((|2*a| * L)^2/2)*n) * M := by
      let F := fun z => H S hs l a (zip z)
      have hi : Integrable F (Q.prod Q) := Hint S hs l a _ _ zipLaw.measurable
      have hmono (x : Fin n → A) : G S hs l a x ≤ ∫ y, F (x,y) ∂Q := by
        let p := fun y : Fin n → A => zip (x,y)
        have hp : Measurable p := zipLaw.measurable.comp (measurable_const.prodMk measurable_id)
        let D := fun j y => diff l a (p y) j
        have hDE (j) : Measurable (D j) := (dmeas l a j).comp hp
        have hdi (j) : Integrable (D j) Q :=
          Integrable.of_bound (hDE j).aestronglyMeasurable (bound a)
            (Filter.Eventually.of_forall fun y => dbound l a (p y) j)
        have hei (j) : Integrable (Real.exp ∘ D j) Q := by
          apply Integrable.of_bound (Real.continuous_exp.measurable.comp (hDE j)).aestronglyMeasurable
            (Real.exp (bound a))
          apply Filter.Eventually.of_forall
          intro y
          change |Real.exp (D j y)| ≤ _
          rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (dbound l a (p y) j))
        have hcenter : center l a x = fun j => ∫ y, D j y ∂Q := by
          ext j
          have hi' (i : Fin n) : Integrable (fun y : Fin n → A => loss (l j) (y i)) Q :=
            (measurePreserving_eval (fun _ : Fin n => P) i).integrable_comp_of_integrable (lossInt _)
          have hev (i : Fin n) : (∫ y : Fin n → A, loss (l j) (y i) ∂Q) = ∫ z, loss (l j) z ∂P :=
            transport (measurePreserving_eval (fun _ : Fin n => P) i) _ (hmeas _)
          change _ = ∫ y : Fin n → A, ∑ i, a * (loss (l j) (x i) - loss (l j) (y i)) ∂Q
          rw [integral_finsetSum Finset.univ (f := fun i (y : Fin n → A) =>
            a * (loss (l j) (x i) - loss (l j) (y i)))
            (fun i _ => ((integrable_const (loss (l j) (x i))).sub (hi' i)).const_mul a)]
          have hterm (i) : (∫ y : Fin n → A, a * (loss (l j) (x i) - loss (l j) (y i)) ∂Q) =
              a * (loss (l j) (x i) - ∫ z, loss (l j) z ∂P) := by
            rw [integral_const_mul, integral_sub (f := fun _ => loss (l j) (x i))
              (g := fun y : Fin n → A => loss (l j) (y i)) (integrable_const _) (hi' i), hev, integral_const]
            simp [Q, Measure.real]
          simp_rw [hterm]
          simp [center, ← Finset.mul_sum, Finset.sum_sub_distrib, Q]
        dsimp only [G]
        rw [hcenter]
        exact ghostJensen Q S hs D (fun j _ => hdi j) (fun j _ => hei j) (Hint S hs l a Q p hp)
      have hgi : Integrable (G S hs l a) Q := hi.integral_prod_left.mono'
        (Gmeas S hs l a).aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
          exact hmono x)
      refine ⟨hgi, ?_⟩
      have hcmp := integral_mono hgi hi.integral_prod_left hmono
      rw [← integral_prod F hi, transport zipLaw _ (Hmeas S hs l a)] at hcmp
      apply hcmp.trans
      have hpair := pairMoment S hs l a
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc] at hpair
      rw [mul_comm _ (n:ℝ)]
      exact le_of_mul_le_mul_left hpair (by positivity : 0 < (2:ℝ)^n)
    have popCont : Continuous (fun l : Λ => ∫ x, loss l x ∂P) :=
      continuous_of_dominated (fun l => (hmeas l).aestronglyMeasurable)
        (fun l => Filter.Eventually.of_forall (fun x => hC _ (hrange l x)))
        (integrable_const C) (Filter.Eventually.of_forall hcont)
    let dev (ω : Omega) (l : Λ) := |(∑ i, loss l (X i ω)) / n - ∫ x, loss l x ∂P|
    have devCont (ω) : Continuous (dev ω) := by
      exact (((continuous_finset_sum _ (fun i _ => hcont (X i ω))).div_const _).sub popCont).abs
    letI : Nonempty Λ := ⟨⟨_, single_mem_stdSimplex ℝ (⟨0, by omega⟩ : Fin M)⟩⟩
    obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq Λ
    let T := 4 * Real.sqrt 2 * L / Real.sqrt n * Real.sqrt (Real.log (2 * M / δ))
    let bad (k : ℕ) := {ω | T < dev ω (q k)}
    change μ {ω | ¬ ∀ l ∈ stdSimplex ℝ (Fin M), _} ≤ _
    apply le_trans (measure_mono (t := ⋃ k, bad k) ?_)
    · rw [measure_iUnion_eq_iSup_accumulate]
      apply iSup_le
      intro k
      let S := Finset.range (k+1)
      have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      let Z := fun ω => S.sup' hS (fun j => dev ω (q j))
      let R := 2 * (M : ℝ) / δ
      have hδp := hδ.1
      have hδu := hδ.2
      have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
      have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hR : 1 < R := (lt_div_iff₀ hδp).mpr (by linarith)
      have hlog := Real.log_pos hR
      change _ ≤ ENNReal.ofReal δ
      have hT : 0 < T := by
        change 0 < 4 * Real.sqrt 2 * L / Real.sqrt n * Real.sqrt (Real.log R)
        positivity
      have hT2 : T^2 * n = 32 * L^2 * Real.log R := by
        change (4 * Real.sqrt 2 * L / Real.sqrt n * Real.sqrt (Real.log R))^2 * n = _
        rw [mul_pow, div_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt hlog.le]
        field_simp
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      let s := 2 * Real.log R / T
      have hs : 0 < s := div_pos (by positivity) hT
      have hsT : s*T = 2*Real.log R := div_mul_cancel₀ _ hT.ne'
      have hopt : 8*s^2*L^2/n = Real.log R := by
        dsimp [s]
        field_simp
        nlinarith [congrArg (fun x : ℝ => x * Real.log R) hT2]
      let W := fun ω => Real.exp (s * Z ω)
      have hinc : Set.accumulate bad k ⊆ {ω | Real.exp (s*T) ≤ W ω} := by
        intro ω hω
        obtain ⟨j,hj,hb⟩ := Set.mem_accumulate.mp hω
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hs.le
        exact (le_of_lt (show T < dev ω (q j) from hb)).trans
          (Finset.le_sup' (fun i => dev ω (q i)) (Finset.mem_range.mpr (by omega : j < k+1)))
      have finish (hw : Integrable W μ)
          (hmom : ∫ ω, W ω ∂μ ≤ 2 * M * Real.exp (8*s^2*L^2/n)) :
          μ (Set.accumulate bad k) ≤ ENNReal.ofReal δ := by
        have hb := mul_meas_ge_le_integral_of_nonneg
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos (s*Z ω)).le) hw (Real.exp (s*T))
        have hprob := (mul_le_mul_of_nonneg_left (measureReal_mono hinc)
          (Real.exp_pos (s*T)).le).trans (hb.trans hmom)
        rw [hsT, two_mul, Real.exp_add, hopt, Real.exp_log (lt_trans zero_lt_one hR)] at hprob
        have heq : R * δ = 2 * M := div_mul_cancel₀ _ hδp.ne'
        have hsmall : μ.real (Set.accumulate bad k) ≤ δ := by
          apply le_of_mul_le_mul_left _ (mul_pos (by linarith : 0 < R) (by linarith : 0 < R) : 0 < R*R)
          nlinarith [congrArg (fun x : ℝ => x*R) heq]
        simpa [Measure.real] using ENNReal.ofReal_le_ofReal hsmall
      have hw : Integrable W μ := by
        have hm (j : ℕ) : Measurable (fun ω => dev ω (q j)) :=
          (((Finset.measurable_sum _ fun i _ => (hmeas (q j)).comp (hXm i)).div_const _).sub
            measurable_const).abs
        have hz : Measurable Z := by
          have he : Z = S.sup' hS (fun j ω => dev ω (q j)) := by
            funext ω
            rw [Finset.sup'_apply]
          rw [he]
          exact Finset.measurable_sup' hS (fun j _ => hm j)
        apply Integrable.of_bound (Real.continuous_exp.measurable.comp (hz.const_mul s)).aestronglyMeasurable
          (Real.exp (s*(C+C))) (Filter.Eventually.of_forall fun ω => ?_)
        change ‖Real.exp (s * Z ω)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hs.le
        apply Finset.sup'_le
        intro j _
        apply (abs_sub _ _).trans
        apply add_le_add
        · rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
          calc
            _ ≤ ∑ i, |loss (q j) (X i ω)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => hC _ (hrange (q j) (X i ω))
            _ = _ := by simp [mul_comm]
        · simpa [Real.norm_eq_abs, Measure.real] using
            (norm_integral_le_of_norm_le_const (μ := P) (f := loss (q j))
              (Filter.Eventually.of_forall fun x => hC _ (hrange (q j) x)))
      apply finish hw
      let a := s / (n:ℝ)
      let sample := fun ω i => X i ω
      have hside (t : ℝ) : Integrable (fun ω => G S hS q t (sample ω)) μ ∧
          (∫ ω, G S hS q t (sample ω) ∂μ) ≤ Real.exp (((|2*t| * L)^2/2)*n) * M := by
        have hp := empMoment S hS q t
        refine ⟨sampleLaw.integrable_comp_of_integrable hp.1, ?_⟩
        have heq : (∫ ω, G S hS q t (sample ω) ∂μ) = ∫ x, G S hS q t x ∂Q := by
          change _ = ∫ x, G S hS q t x ∂(Measure.pi (fun _ : Fin n => P))
          rw [← sampleLaw.map_eq, integral_map sampleLaw.aemeasurable (Gmeas S hS q t).aestronglyMeasurable]
        exact heq.le.trans hp.2
      have hp := hside a
      have hm := hside (-a)
      have hpoint (ω) : W ω ≤ G S hS q a (sample ω) + G S hS q (-a) (sample ω) := by
        obtain ⟨j,hj,he⟩ := S.exists_mem_eq_sup' hS (fun j => dev ω (q j))
        let e := (∑ i, loss (q j) (X i ω)) / n - ∫ x, loss (q j) x ∂P
        have ep : center q a (sample ω) j = s*e := by
          dsimp [center, a, sample, e]
          field_simp
        have em : center q (-a) (sample ω) j = -(s*e) := by
          change -a * _ = _
          rw [neg_mul, ← ep]
        change Real.exp (s * S.sup' hS (fun j => dev ω (q j))) ≤ _
        rw [he]
        change Real.exp (s*|e|) ≤ _
        by_cases h : 0 ≤ e
        · rw [abs_of_nonneg h, ← ep]
          exact (Real.exp_le_exp.mpr (Finset.le_sup' (center q a (sample ω)) hj)).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
        · rw [abs_of_nonpos (le_of_not_ge h), mul_neg, ← em]
          exact (Real.exp_le_exp.mpr (Finset.le_sup' (center q (-a) (sample ω)) hj)).trans
            (le_add_of_nonneg_left (Real.exp_pos _).le)
      have hi := integral_mono hw (hp.1.add hm.1) hpoint
      simp only [Pi.add_apply] at hi
      rw [integral_add hp.1 hm.1] at hi
      have heq : ((|2*a| * L)^2/2)*n ≤ 8*s^2*L^2/n := by
        rw [abs_of_nonneg (by dsimp [a]; positivity : 0 ≤ 2*a)]
        dsimp [a]
        field_simp
        nlinarith [sq_nonneg (s*L)]
      have he := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr heq) (Nat.cast_nonneg M (α := ℝ))
      have hnexp : |2 * -a| = |2*a| := by rw [mul_neg, abs_neg]
      have hneg := hm.2
      rw [hnexp] at hneg
      linarith [hp.2, hneg]
    · intro ω hw
      by_contra hc
      apply hw
      intro l hl
      apply hq.induction_on (p := fun t => dev ω t ≤ T) (⟨l,hl⟩ : Λ)
        (isClosed_le (devCont ω) continuous_const)
      intro k
      exact le_of_not_gt (fun hh => hc (Set.mem_iUnion.mpr ⟨k,hh⟩))

  have oracleStep (ω : Omega) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
      (hf : IsNPClassifier h φ α (kappa L M δ) Finset.univ (fun i => Xm i ω)
        Finset.univ (fun i => Xp i ω) f)
      (hg : g ∈ HphiEmp h φ Finset.univ (fun i => Xm i ω)
        (α - kappa L M δ / Real.sqrt nm))
      (D : ℝ)
      (hfdev : phiTypeII Pp φ f ≤ empPhiTypeII φ Finset.univ (fun i => Xp i ω) f + D)
      (hgdev : empPhiTypeII φ Finset.univ (fun i => Xp i ω) g ≤ phiTypeII Pp φ g + D) :
      phiTypeII Pp φ f ≤ phiTypeII Pp φ g + 2 * D := by
    have hopt := hf.2 g (by simpa using hg)
    linarith
  have ga_range (h : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (hh : IsBaseFamily h)
      {l : Fin M → ℝ} (hl : l ∈ stdSimplex ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin d)) :
      convComb h l x ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨hl0, hl1⟩ := hl
    unfold convComb
    constructor
    · calc (-1 : ℝ) = ∑ j, l j * (-1) := by rw [← Finset.sum_mul, hl1]; ring
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((hh j).2 x).1 (hl0 j)
    · calc ∑ j, l j * h j x ≤ ∑ j, l j * 1 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ((hh j).2 x).2 (hl0 j)
        _ = 1 := by rw [← Finset.sum_mul, hl1]; ring

  have ga_meas (h : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (hh : IsBaseFamily h)
      (l : Fin M → ℝ) : Measurable (convComb h l) := by
    unfold convComb
    exact Finset.measurable_sum _ fun j _ => (hh j).1.const_mul _

  have ga_int (φ : ℝ → ℝ) (hφ : IsConvexSurrogate φ) (P : Measure (EuclideanSpace ℝ (Fin d)))
      [inst : IsProbabilityMeasure P] (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Measurable f)
      (hr : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) : Integrable (fun x => φ (f x)) P := by
    set ψ : ℝ → ℝ := fun u => φ ((Set.projIcc (-1 : ℝ) 1 (by norm_num) u : ℝ)) with hψ
    have hψc : Continuous ψ := hφ.2.2.1.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) (fun u => (Set.projIcc _ _ _ u).2)
    have he : (fun x => φ (f x)) = fun x => ψ (f x) := by
      funext x; simp only [hψ]; rw [Set.projIcc_of_mem _ (hr x)]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.2.2.1
    rw [he]
    refine Integrable.of_bound (hψc.measurable.comp hf).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [hψ]; rw [Set.projIcc_of_mem _ (hr x)]; exact hC _ (hr x)

  have ga_bdd (h : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (hh : IsBaseFamily h)
      (Pm Pp : Measure (EuclideanSpace ℝ (Fin d))) (φ : ℝ → ℝ) (hφ : IsConvexSurrogate φ) (a : ℝ) :
      BddBelow (phiTypeII Pp φ '' Hphi h Pm φ a) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, ⟨⟨l, hl, rfl⟩, _⟩, rfl⟩
    unfold phiTypeII
    refine integral_nonneg fun x => hφ.1 _ ?_
    have := ga_range h hh hl x
    constructor <;> linarith [this.1, this.2]

  have perturb (ν₀ : ℝ) (hν₀ : 0 < ν₀)
      (hne : (Hphi h Pm φ (α - ν₀)).Nonempty) (ν : ℝ) (hν : ν ∈ Set.Ioc 0 ν₀) :
      minPhiTypeII h Pm Pp φ (α - ν) - minPhiTypeII h Pm Pp φ α ≤ (ν / ν₀) * φ 1 := by
    obtain ⟨hν0, hνν⟩ := hν
    have hneg : ∀ {l : Fin M → ℝ}, l ∈ stdSimplex ℝ (Fin M) → ∀ x,
        -convComb h l x ∈ Set.Icc (-1 : ℝ) 1 := fun hl x => by
      have := ga_range h hh hl x; constructor <;> linarith [this.1, this.2]
    have hφ1 : 0 ≤ φ 1 := hφ.1 1 ⟨by norm_num, le_rfl⟩
    obtain ⟨_, ⟨l0, hl0, rfl⟩, hf0⟩ := hne
    set θ2 : ℝ := ν / ν₀ with hθ2
    set θ1 : ℝ := 1 - θ2 with hθ1
    have h2 : 0 ≤ θ2 := by positivity
    have h2' : θ2 ≤ 1 := by rw [hθ2, div_le_one hν₀]; linarith
    have h1 : 0 ≤ θ1 := by linarith
    have hs : θ1 + θ2 = 1 := by ring
    have hII0 : phiTypeII Pp φ (convComb h l0) ≤ φ 1 := by
      unfold phiTypeII
      have j := ga_int φ hφ Pp (fun x => -convComb h l0 x) (ga_meas h hh l0).neg (hneg hl0)
      calc ∫ x, φ (-convComb h l0 x) ∂Pp ≤ ∫ _x, φ 1 ∂Pp :=
            integral_mono j (integrable_const _) fun x => hφ.2.1 (hneg hl0 x) ⟨by norm_num, le_rfl⟩ (hneg hl0 x).2
        _ = φ 1 := by simp
    have key : ∀ f ∈ Hphi h Pm φ α,
        minPhiTypeII h Pm Pp φ (α - ν) - θ2 * φ 1 ≤ phiTypeII Pp φ f := by
      rintro _ ⟨⟨l1, hl1, rfl⟩, hf1⟩
      have hl : θ1 • l1 + θ2 • l0 ∈ stdSimplex ℝ (Fin M) := convex_stdSimplex ℝ (Fin M) hl1 hl0 h1 h2 hs
      have hcc : ∀ x, convComb h (θ1 • l1 + θ2 • l0) x = θ1 * convComb h l1 x + θ2 * convComb h l0 x := by
        intro x; simp only [convComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      have i1 := ga_int φ hφ Pm _ (ga_meas h hh l1) (ga_range h hh hl1)
      have i2 := ga_int φ hφ Pm _ (ga_meas h hh l0) (ga_range h hh hl0)
      have j1 := ga_int φ hφ Pp (fun x => -convComb h l1 x) (ga_meas h hh l1).neg (hneg hl1)
      have j2 := ga_int φ hφ Pp (fun x => -convComb h l0 x) (ga_meas h hh l0).neg (hneg hl0)
      have i0 := ga_int φ hφ Pm _ (ga_meas h hh _) (ga_range h hh hl)
      have j0 := ga_int φ hφ Pp (fun x => -convComb h (θ1 • l1 + θ2 • l0) x) (ga_meas h hh _).neg (hneg hl)
      have hI : phiTypeI Pm φ (convComb h (θ1 • l1 + θ2 • l0)) ≤ α - ν := by
        have : phiTypeI Pm φ (convComb h (θ1 • l1 + θ2 • l0)) ≤
            θ1 * phiTypeI Pm φ (convComb h l1) + θ2 * phiTypeI Pm φ (convComb h l0) := by
          unfold phiTypeI
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
          refine integral_mono i0 ((i1.const_mul _).add (i2.const_mul _)) fun x => ?_
          simp only [hcc]
          have := hφ.2.2.2.1.2 (ga_range h hh hl1 x) (ga_range h hh hl0 x) h1 h2 hs
          simpa [smul_eq_mul] using this
        have e1 := mul_le_mul_of_nonneg_left hf1 h1
        have e2 := mul_le_mul_of_nonneg_left hf0 h2
        have : θ1 * α + θ2 * (α - ν₀) = α - ν := by
          rw [hθ1, hθ2]; field_simp; ring
        linarith
      have hII : phiTypeII Pp φ (convComb h (θ1 • l1 + θ2 • l0)) ≤
          θ1 * phiTypeII Pp φ (convComb h l1) + θ2 * phiTypeII Pp φ (convComb h l0) := by
        unfold phiTypeII
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (j1.const_mul _) (j2.const_mul _)]
        refine integral_mono j0 ((j1.const_mul _).add (j2.const_mul _)) fun x => ?_
        simp only [hcc]
        have := hφ.2.2.2.1.2 (hneg hl1 x) (hneg hl0 x) h1 h2 hs
        rw [show -(θ1 * convComb h l1 x + θ2 * convComb h l0 x) =
          θ1 • (-convComb h l1 x) + θ2 • (-convComb h l0 x) by simp [smul_eq_mul]; ring]
        simpa [smul_eq_mul] using this
      have hg := (csInf_le (ga_bdd h hh Pm Pp φ hφ _) ⟨_, ⟨⟨_, hl, rfl⟩, hI⟩, rfl⟩).trans hII
      have hnn : 0 ≤ phiTypeII Pp φ (convComb h l1) := by
        unfold phiTypeII
        exact integral_nonneg fun x => hφ.1 _ (hneg hl1 x)
      have e3 : θ1 * phiTypeII Pp φ (convComb h l1) ≤ phiTypeII Pp φ (convComb h l1) := by
        nlinarith
      have e4 := mul_le_mul_of_nonneg_left hII0 h2
      change minPhiTypeII h Pm Pp φ (α - ν) - θ2 * φ 1 ≤ phiTypeII Pp φ (convComb h l1)
      unfold minPhiTypeII at hg ⊢
      linarith
    have hneα : (Hphi h Pm φ α).Nonempty :=
      ⟨_, ⟨⟨l0, hl0, rfl⟩, hf0.trans (by linarith)⟩⟩
    have hle : minPhiTypeII h Pm Pp φ (α - ν) - θ2 * φ 1 ≤ minPhiTypeII h Pm Pp φ α := by
      apply le_csInf (hneα.image _)
      rintro _ ⟨f, hf, rfl⟩; exact key f hf
    linarith only [hle]
  let b := epsBar h Pm φ α
  let A := (1-b)*α
  let K := kappa L M δ
  let m := Real.sqrt nm
  let η := K/m
  obtain ⟨e, _, he, hfe⟩ := hA1
  have ha := hα.1
  have bb : BddBelow {u : ℝ | (Hphi h Pm φ (u*α)).Nonempty} := by
    refine ⟨0, ?_⟩
    rintro u ⟨_, ⟨l,hl,rfl⟩,hr⟩
    have nn : 0 ≤ phiTypeI Pm φ (convComb h l) :=
      integral_nonneg fun x => hφ.1 _ (ga_range h hh hl x)
    by_contra! hu
    linarith only [nn, hr, mul_neg_of_neg_of_pos hu ha]
  have hb : b < 1 := lt_of_le_of_lt (csInf_le bb hfe) he
  have hA : 0 < A := mul_pos (sub_pos.mpr hb) ha
  have hm : 0 < m := Real.sqrt_pos.2 (by exact_mod_cast hnm1.trans_lt' Nat.zero_lt_one)
  have hk : 0 < K := by
    have hlog : 0 < Real.log (2 * (M:ℝ) / δ) := Real.log_pos (by
      apply (lt_div_iff₀ hδ.1).2
      have : (2:ℝ) ≤ M := by exact_mod_cast hM
      linarith [hδ.2])
    dsimp [K,kappa]
    positivity
  have hη := div_pos hk hm
  have hsq : (4*K/A)^2 ≤ (nm:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnm)
  have hrt : 4*K/A ≤ m := by
    have := Real.sq_sqrt (Nat.cast_nonneg nm (α := ℝ))
    dsimp [m]
    exact Real.le_sqrt_of_sq_le hsq
  have hsmall : 2*η ≤ A/2 := by
    have hmul := (div_le_iff₀ hA).mp hrt
    dsimp [η]
    rw [mul_div_assoc', div_le_iff₀ hm]
    linarith only [hmul]
  obtain ⟨u, hu, hul⟩ := exists_lt_of_csInf_lt (s := {u : ℝ | (Hphi h Pm φ (u*α)).Nonempty})
    ⟨e,hfe⟩ (show b < (1+b)/2 by linarith only [hb])
  obtain ⟨g,hg,hgr⟩ := hu
  have hgmid : phiTypeI Pm φ g ≤ α-A/2 := by
    dsimp [A]
    linarith only [hgr, mul_lt_mul_of_pos_right hul ha]
  have pert := perturb (A/2) (by positivity) ⟨g,hg,hgmid⟩ (2*η) ⟨by linarith only [hη],hsmall⟩
  have feasible : (Hphi h Pm φ (α-2*η)).Nonempty := ⟨g,hg,hgmid.trans (by linarith only [hsmall])⟩
  have dom {f} (hf : f ∈ HConv h) : typeI Pm f ≤ phiTypeI Pm φ f := by
    obtain ⟨l,hl,rfl⟩ := hf
    let s := {x | 0 ≤ convComb h l x}
    have hs : MeasurableSet s := measurableSet_le measurable_const (ga_meas h hh l)
    have hi := (integrable_const (1 : ℝ) (μ := Pm)).indicator hs
    have hc := integral_mono hi (ga_int φ hφ Pm _ (ga_meas h hh l) (ga_range h hh hl)) (fun x => by
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        change 1 ≤ φ _
        rw [← hφ.2.2.2.2]
        exact hφ.2.1 (by norm_num) (ga_range h hh hl x) hx
      · rw [Set.indicator_of_notMem hx]
        exact hφ.1 _ (ga_range h hh hl x))
    simpa [typeI, phiTypeI, integral_indicator hs, s, Measure.real] using hc
  let D (n : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) (ψ : ℝ → ℝ)
      (X : Fin n → Omega → EuclideanSpace ℝ (Fin d)) :=
    {ω | ¬ ∀ f ∈ HConv h, |empPhiTypeI ψ Finset.univ (fun i => X i ω) f -
        phiTypeI P ψ f| ≤ K / Real.sqrt n}
  have bound {n : ℕ} (hn : 1 ≤ n) (P : Measure (EuclideanSpace ℝ (Fin d)))
      [instP : IsProbabilityMeasure P] (ψ : ℝ → ℝ) (hlip : LipschitzOnWith L.toNNReal ψ (Set.Icc (-1) 1))
      (X : Fin n → Omega → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, Measurable (X i))
      (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i) = P) : μ (D n P ψ X) ≤ ENNReal.ofReal δ := by
    refine le_trans (measure_mono ?_) (deviation hn P ψ hlip X hx hi hl)
    intro ω bad good
    apply bad
    rintro _ ⟨l,lh,rfl⟩
    have eqn : K / Real.sqrt n = 4 * Real.sqrt 2 * L / Real.sqrt n * Real.sqrt (Real.log (2*M/δ)) := by
      dsimp [K,kappa]
      ring
    simpa only [empPhiTypeI,phiTypeI,Finset.card_univ,Fintype.card_fin,eqn] using good l lh
  let ψ := fun x : ℝ => φ (-x)
  have negmem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : -x ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have lp : LipschitzOnWith L.toNNReal ψ (Set.Icc (-1) 1) := by
    intro x hx y hy
    simpa only [ψ,edist_neg_neg] using hLip (negmem hx) (negmem hy)
  refine le_trans (measure_mono (t := D nm Pm φ Xm ∪ D np Pp ψ Xp) ?_) ?_
  · intro ω bad
    by_contra outside
    have gm : ∀ f ∈ HConv h, |empPhiTypeI φ Finset.univ (fun i => Xm i ω) f -
        phiTypeI Pm φ f| ≤ η := by
      by_contra contra
      exact outside (Or.inl contra)
    let J := K / Real.sqrt np
    have gp : ∀ f ∈ HConv h, |empPhiTypeII φ Finset.univ (fun i => Xp i ω) f -
        phiTypeII Pp φ f| ≤ J := by
      by_contra contra
      exact outside (Or.inr contra)
    apply bad
    intro f hf
    have hfH := hf.1.1
    have hemp : empPhiTypeI φ Finset.univ (fun i => Xm i ω) f ≤ α-η := by simpa [η,K,m] using hf.1.2
    refine ⟨⟨dom hfH, by linarith only [hemp,(abs_le.mp (gm f hfH)).1]⟩, ?_⟩
    have lower : phiTypeII Pp φ f - 2*J ≤ minPhiTypeII h Pm Pp φ (α-2*η) := by
      apply le_csInf (feasible.image _)
      rintro _ ⟨v,hv,rfl⟩
      have ev : empPhiTypeI φ Finset.univ (fun i => Xm i ω) v ≤ α-η := by
        linarith only [hv.2,(abs_le.mp (gm v hv.1)).2]
      have c := oracleStep ω f v hf ⟨hv.1,ev⟩ J (by linarith only [(abs_le.mp (gp f hfH)).1])
        (by linarith only [(abs_le.mp (gp v hv.1)).2])
      linarith only [c]
    change _ ≤ 4*φ 1*K/(A*m) + 2*K/Real.sqrt np
    have eq1 : 2*η/(A/2)*φ 1 = 4*φ 1*K/(A*m) := by dsimp [η]; ring
    have eq2 : 2*J = 2*K/Real.sqrt np := by dsimp [J]; ring
    rw [eq1] at pert
    rw [eq2] at lower
    linarith only [pert, lower]
  · refine (measure_union_le _ _).trans ?_
    have both := add_le_add (bound hnm1 Pm φ hLip Xm hXm hXmind hXmlaw)
      (bound hnp Pp ψ lp Xp hXp hXpind hXplaw)
    rwa [← ENNReal.ofReal_add hδ.1.le hδ.1.le, ← two_mul] at both

end NeymanPearsonClassification
