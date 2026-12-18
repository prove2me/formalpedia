-- Prove2me | solution 1 for StationaryBipMatching.offline_independent_tail_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:42:29.140679+00:00
-- url     : https://prove2.me/submissions/b42246a5-0849-4f1e-9e0d-d709a15ae2f7

import Theorems.hex_57.hex_7b.Thm_StationaryBipMatching_poisson_two_weight_bound

open StationaryBipMatching MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Classical

private lemma chord {t z : ℝ} (ht : 0<t) (hz : 0≤z) (hzt : z≤t) :
    ((1-exp (-t/2))/t)*z ≤ 1-exp (-z/2) := by
  let v := z/t
  have hv : 0≤v := div_nonneg hz ht.le
  have hv' : v≤1 := (div_le_one ht).mpr hzt
  have e := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-t/2)) (sub_nonneg.mpr hv') hv (sub_add_cancel 1 v)
  have he : v*(-t/2) = -z/2 := by dsimp [v]; field_simp
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one,he] at e
  dsimp only [v] at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith

private lemma chord_strict {t : ℝ} (ht : 0<t) (ht' : t<1) :
    1-exp (-(1:ℝ)/2) < (1-exp (-t/2))/t := by
  have e := strictConvexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-(1:ℝ)/2)) (by norm_num)
    (sub_pos.mpr ht') ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at e
  rw [show t*(-1/2) = -t/2 by ring] at e
  apply (lt_div_iff₀ ht).mpr
  linarith

private noncomputable def miss (d : ℝ) := (1+d) * exp (-d)

private lemma miss_anti {d e : ℝ} (he : 0≤e) (h : e≤d) : miss d ≤ miss e := by
  have hh := Real.add_one_le_exp (d-e)
  have hex := Real.one_le_exp (sub_nonneg.mpr h)
  have h₁ : 1+d ≤ (1+e)*exp (d-e) := by nlinarith [mul_nonneg he (sub_nonneg.mpr hex)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-d)).le
  simpa only [mul_assoc,← Real.exp_add,show d-e + -d = -e by ring,miss] using h₂

private lemma miss_lt {d : ℝ} (hd : 0<d) : miss d < 1 := by
  rw [miss,Real.exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)]
  linarith [Real.add_one_lt_exp hd.ne']

private lemma scalar_improvement (ρ κ : ℝ) (hρ : 0<ρ) (hρ' : ρ≤1) (hκ : 0<κ) :
    ∃ η : ℝ, 0<η ∧ ∀ z h d : ℝ, 0≤z → z≤1 → z/2≤h → 0≤d →
      (z≤1-ρ/2 ∨ z/2+κ≤h ∨ ρ/8≤d) →
      (1-exp (-1/2)+η)*z ≤ 1-miss d * exp (-h) := by
  let t := 1-ρ/2
  have ht : 0<t := by dsimp [t]; linarith
  have ht' : t<1 := by dsimp [t]; linarith
  let base := 1-exp (-1/2)
  let g₀ := (1-exp (-t/2))/t - base
  let g₁ := (1-exp (-κ))*exp (-1/2)
  let g₂ := (1-miss (ρ/8))*exp (-1/2)
  have g₀p : 0<g₀ := sub_pos.mpr (chord_strict ht ht')
  have g₁p : 0<g₁ := mul_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (exp_pos _)
  have g₂p : 0<g₂ := mul_pos (sub_pos.mpr (miss_lt (by positivity))) (exp_pos _)
  let η := min g₀ (min g₁ g₂)
  have hη : 0<η := lt_min g₀p (lt_min g₁p g₂p)
  refine ⟨η,hη,?_⟩
  intro z h d hz hz' hh hd hcases
  have md : miss d ≤ 1 := by simpa [miss] using miss_anti (e:=0) le_rfl hd
  have md' : 0 ≤ miss d := mul_nonneg (by linarith) (exp_pos _).le
  have hbase : base*z ≤ 1-exp (-z/2) := by simpa [base] using chord (t:=1) (by norm_num) hz hz'
  have hfloor : exp (-1/2) ≤ exp (-z/2) := exp_le_exp.mpr (by linarith)
  have hmono : exp (-h) ≤ exp (-z/2) := exp_le_exp.mpr (by linarith)
  rcases hcases with h₀|h₁|h₂
  · have hmiss := mul_le_mul md hmono (exp_pos _).le zero_le_one
    have hest := chord ht hz h₀
    have hη₀ : η≤g₀ := min_le_left .. 
    dsimp only [g₀,base] at hη₀
    nlinarith [mul_nonneg (sub_nonneg.mpr hη₀) hz]
  · have hη₁ : η≤g₁ := le_trans (min_le_right ..) (min_le_left ..)
    have hcmp : exp (-h) ≤ exp (-z/2) * exp (-κ) := by
      rw [← exp_add]; apply exp_le_exp.mpr; linarith
    have hmiss := mul_le_mul md hcmp (exp_pos _).le zero_le_one
    have hb := mul_le_mul_of_nonneg_left hfloor (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith : -κ≤0)))
    dsimp only [g₁,base] at *
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hz')]
  · have hη₂ : η≤g₂ := le_trans (min_le_right ..) (min_le_right ..)
    have hcmp := miss_anti (show 0≤ρ/8 by positivity) h₂
    have hmiss := mul_le_mul hcmp hmono (exp_pos _).le (md'.trans hcmp)
    have hb := mul_le_mul_of_nonneg_left hfloor (sub_nonneg.mpr (miss_lt (show 0<ρ/8 by positivity)).le)
    dsimp only [g₂,base] at *
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hz')]

private lemma abundance (t : ℝ) (ht : 0<t) :
    let u := 1-exp (-t)
    0<u ∧ u≤t ∧ (t≤1 → t≤2*u) ∧
      (1≤t → (1/2 + exp (-2)/4)*(u+t) ≤ t) := by
  dsimp only
  have h₀ : 0<1-exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h₁ := Real.add_one_le_exp (-t)
  refine ⟨h₀,by linarith,?_,?_⟩
  · intro ht'
    have h := Real.add_one_le_exp t
    have hm := mul_le_mul_of_nonneg_right h (exp_pos (-t)).le
    rw [add_mul,← exp_add,add_neg_cancel,exp_zero,one_mul] at hm
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') h₀.le]
  · intro ht'
    have h₂ := (exp_pos (-2)).le
    have h₃ : exp (-2) ≤ 1/2 := by
      rw [show (-2:ℝ) = -(2:ℝ) by norm_num,exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 2])
    have h₄ : 1-exp (-t) ≤ (1-exp (-2))*t := by
      by_cases e : t≤2
      · have h := exp_le_exp.mpr (by linarith : (-2:ℝ) ≤ -t)
        nlinarith [mul_nonneg (by linarith : 0≤1-exp (-2)) (sub_nonneg.mpr ht')]
      · nlinarith [exp_pos (-t),mul_nonneg (by linarith : 0≤1/2-exp (-2)) ht.le]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0≤1/2+exp (-2)/4 by positivity)
    nlinarith [mul_nonneg (sq_nonneg (exp (-2))) ht.le]

theorem solution : ∃ η : ℝ, 0 < η ∧ ∀ {m k : ℕ} (M : Market m k) (x : LPSol m k),
    M.offFeasible x → ∀ (j : Fin k) (H : Finset (Fin m)) (R : Fin m → ℝ≥0),
    (∀ i, let t := M.offRate i / M.patience i
          let u := 1 - Real.exp (-t)
          t*u/(u+t) ≤ R i) →
    (1-1/Real.sqrt (Real.exp 1)+η) * ((∑ i ∈ H, x.edge i j)/M.onRate j) ≤
      ∫ n : Fin m → ℕ, min 1 (∑ i ∈ H, M.pOff x i j * (n i : ℝ)) ∂(Measure.pi fun i => poissonMeasure (R i)) := by
  classical
  let ρ := exp (-4)
  let a := exp (-2)/4
  have hρ : 0<ρ := exp_pos _
  have hρ' : ρ≤1 := exp_le_one_iff.mpr (by norm_num)
  have ha : 0<a := by dsimp [a]; positivity
  obtain ⟨η,hη,hmain⟩ := scalar_improvement ρ (a*(ρ/4)) hρ hρ' (by positivity)
  refine ⟨η,hη,?_⟩
  intro m k M x hx j H R hR
  let t := fun i => M.offRate i / M.patience i
  let u := fun i => 1-exp (-t i)
  let v := fun i => if i ∈ H then x.edge i j / M.onRate j else 0
  let p := fun i => if i ∈ H then M.pOff x i j else 0
  let c := fun i => if p i ≤ 1/2 then (1/2:ℝ) else 1
  let s := fun i => p i * R i / c i
  let z := ∑ i, v i
  let h := ∑ i, p i * R i
  let d := ∑ i, (1-c i)*s i
  have ht (i) : 0<t i := div_pos (M.offRate_pos i) (M.patience_pos i)
  have hu (i) : 0<u i := (abundance _ (ht i)).1
  have hv (i) : 0≤v i := by dsimp [v]; split <;> first | exact div_nonneg (hx.2.2.1 i j) (M.onRate_pos j).le | rfl
  have v_eq (i) : p i * u i = v i := by
    by_cases hi : i∈H <;> simp [p,v,hi,Market.pOff,u,t,(hu i).ne',show 1-exp (-(M.offRate i/M.patience i))≠0 from (hu i).ne']
  have hp (i) : 0≤p i ∧ p i≤1 := by
    by_cases hi : i∈H
    · have h' := hx.2.1 j {i}
      simp only [Finset.sum_singleton] at h'
      simp only [p,if_pos hi,Market.pOff]
      exact ⟨div_nonneg (div_nonneg (hx.2.2.1 i j) (M.onRate_pos j).le) (hu i).le,
        (div_le_one (hu i)).mpr ((div_le_iff₀ (M.onRate_pos j)).mpr (by simpa [mul_comm,u,t] using h'))⟩
    · simp [p,hi]
  have hc (i) : 1/2≤c i ∧ c i≤1 := by dsimp [c]; split <;> norm_num
  have pc (i) : p i≤c i := by dsimp [c]; split <;> first | assumption | exact (hp i).2
  have ss (i) : 0 ≤ s i := div_nonneg (mul_nonneg (hp i).1 (R i).coe_nonneg) (by linarith [(hc i).1])
  have hd : 0≤d := Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hc i).2) (ss i)
  have flow (S : Finset (Fin m)) : ∑ i ∈ S, x.edge i j / M.onRate j ≤ 1-exp (-(∑ i ∈ S,t i)) := by
    rw [← Finset.sum_div]; apply (div_le_iff₀ (M.onRate_pos j)).mpr
    rw [mul_comm]; exact hx.2.1 j S
  have hz_eq : z = (∑ i ∈ H, x.edge i j)/M.onRate j := by simp [z,v,Finset.sum_div,← Finset.sum_filter]
  have hz : 0≤z := Finset.sum_nonneg fun i _ => hv i
  have hz' : z≤1 := by rw [hz_eq,Finset.sum_div]; linarith [flow H,exp_pos (-(∑ i ∈ H,t i))]
  have edge (i : Fin m) (b : ℝ) (hb : b*(u i+t i) ≤ t i) :
      b*v i ≤ p i * R i := by
    have H₁ : b*u i ≤ t i*u i/(u i+t i) := (le_div_iff₀ (add_pos (hu i) (ht i))).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hb (hu i).le])
    have H₂ := mul_le_mul_of_nonneg_left (H₁.trans (hR i)) (hp i).1
    rw [← v_eq]; nlinarith
  let good := fun i => if 1≤t i then v i else 0
  let small := fun i => if p i≤1/2 then v i else 0
  have good_nn (i) : 0≤good i := by dsimp [good]; split <;> simp [hv]
  have eh (i) : v i/2 + a*good i ≤ p i * R i := by
    by_cases hg : 1≤t i
    · have he := edge i (1/2+a) ((abundance _ (ht i)).2.2.2 hg)
      simp only [good,if_pos hg]; linarith
    · have he := edge i (1/2) (by linarith [(abundance _ (ht i)).2.1])
      simp only [good,if_neg hg,mul_zero,add_zero]; linarith
  have eh' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => eh i)
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] at eh'
  change z/2 + a*(∑ i, good i) ≤ h at eh'
  have hbase : z/2 ≤ h := by linarith [mul_nonneg ha.le (Finset.sum_nonneg (s:=Finset.univ) fun i _ => good_nn i)]
  have ed (i) : small i / 2 ≤ (1-c i)*s i := by
    by_cases hp' : p i≤1/2
    · simp only [small,s,c,if_pos hp']
      nlinarith [eh i,mul_nonneg ha.le (good_nn i)]
    · simp only [small,s,c,if_neg hp',sub_self,zero_mul,zero_div,le_refl]
  have ed' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ed i)
  rw [← Finset.sum_div] at ed'
  let S := H.filter (fun i => t i<1 ∧ 1/2<p i)
  have tv (i) (hi : i∈S) : t i ≤ 4*v i := by
    obtain ⟨_,ht',hp'⟩ := Finset.mem_filter.mp hi
    have he := (abundance _ (ht i)).2.2.1 ht'.le
    rw [← v_eq]; nlinarith [mul_le_mul_of_nonneg_right hp'.le (hu i).le]
  have hsub : ∑ i ∈ S, v i ≤ z := Finset.sum_le_univ_sum_of_nonneg fun i => hv i
  have hT := Finset.sum_le_sum (s:=S) (fun i hi => tv i hi)
  rw [← Finset.mul_sum] at hT
  have boundT : ∑ i ∈ S, t i ≤ 4 := by linarith
  have hS : ∑ i ∈ S, v i ≤ 1-ρ := by
    have he : ∑ i ∈ S, v i = ∑ i ∈ S, x.edge i j / M.onRate j := Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).1
    rw [he]; linarith [flow S,exp_le_exp.mpr (by linarith : (-4 : ℝ) ≤ -(∑ i ∈ S,t i))]
  have hpart : z ≤ (∑ i ∈ S, v i) + (∑ i,good i) + ∑ i,small i := by
    rw [show (∑ i ∈ S,v i) = ∑ i, if i∈S then v i else 0 by simp [← Finset.sum_filter],← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hI : i ∈ H
    · by_cases hg : 1 ≤ t i
      · have hS' : i ∉ S := fun h => (Finset.mem_filter.mp h).2.1.not_ge hg
        simp only [good,if_pos hg,if_neg hS',zero_add]
        have hs0 : 0 ≤ small i := by dsimp [small]; split <;> first | exact hv i | rfl
        linarith
      · by_cases hp' : p i ≤ 1/2
        · have hS' : i ∉ S := fun h => (Finset.mem_filter.mp h).2.2.not_ge hp'
          simp only [good,small,if_neg hg,if_pos hp',if_neg hS',add_zero,zero_add,le_refl]
        · have hS' : i ∈ S := Finset.mem_filter.mpr ⟨hI,lt_of_not_ge hg,lt_of_not_ge hp'⟩
          simp only [good,small,if_neg hg,if_neg hp',if_pos hS',add_zero,zero_add,le_refl]
    · have hS' : i ∉ S := fun h => hI (Finset.mem_filter.mp h).1
      simp [good,small,v,hI,hS']
  have tri : z≤1-ρ/2 ∨ z/2+a*(ρ/4)≤h ∨ ρ/8≤d := by
    by_cases h₀ : z≤1-ρ/2
    · exact .inl h₀
    by_cases h₁ : ρ/4 ≤ ∑ i,good i
    · exact Or.inr (Or.inl (by nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le]))
    exact Or.inr (Or.inr (by change _≤∑ i, (1-c i)*s i; linarith))
  have last := hmain z h d hz hz' hbase hd tri
  have comp := poisson_two_weight_bound R p c (fun i => ⟨(hp i).1,pc i⟩) hc
  have sumid : (∑ i,s i) = h+d := by
    dsimp [h,d]; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro i _; dsimp [s]; field_simp [show c i ≠ 0 by linarith [(hc i).1]]; ring
  change 1-(1+d)*exp (-(∑ i,s i)) ≤ _ at comp
  rw [sumid,neg_add_rev,exp_add,← mul_assoc] at comp
  have final := last.trans comp
  have he : 1 / sqrt (exp 1) = exp (-1/2) := by rw [← Real.exp_half,one_div,← Real.exp_neg]; congr 1; ring
  rw [he,← hz_eq]
  simpa only [p,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] using final
