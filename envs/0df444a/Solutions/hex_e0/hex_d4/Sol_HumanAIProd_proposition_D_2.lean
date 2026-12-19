-- Prove2me | solution 1 for HumanAIProd.proposition_D_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:48.944022+00:00
-- url     : https://prove2.me/submissions/b618a617-b8ff-423b-8d58-52470705e247

import Mathlib
import Definitions.hex_f4.hex_d7.Def_HumanAIProd_Literacy

open HumanAIProd Set Filter

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩


private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma increments {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {x y a b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (ha : 0 ≤ a) (hab : a ≤ b) :
    p (y+b) - p (x+b) ≤ p (y+a) - p (x+a) := by
  let f := fun z => p (z+b) - p (z+a)
  have hd (z : ℝ) : HasDerivAt f (deriv p (z+b) - deriv p (z+a)) z := by
    simpa [f, Function.comp_def] using!
      (((hp.diff (z+b)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const b)).sub
        ((hp.diff (z+a)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const a)))
  have hf : Differentiable ℝ f := fun z => (hd z).differentiableAt
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv]
    exact sub_nonpos.2 (hp.concave.antitoneOn_deriv (fun t _ => hp.diff t)
      (add_nonneg hz' ha) (add_nonneg hz' (ha.trans hab)) (by linarith))
  have ht := hm hx (hx.trans hxy) hxy
  unfold f at ht
  linarith

private lemma best {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {u v q : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let f := fun e => q*p (e+u) + (1-q)*p (e+v) - γ*e
    IsGreatest {e : ℝ | 0 ≤ e ∧ ∀ y, 0 ≤ y → f y ≤ f e} (largestMaximizer f) := by
  intro f
  apply optimizer
  · have hp' := hp.diff.continuous
    unfold f
    fun_prop
  · filter_upwards [growthTail hp u (f 0), eventually_ge_atTop 0] with e he he'
    apply lt_of_le_of_lt _ he
    have hm := hp.mono (add_nonneg he' hv) (add_nonneg he' (hv.trans hu))
      (add_le_add_right hu e)
    change q*p (e+u) + (1-q)*p (e+v) - γ*e ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.2 hq')]

private lemma compareBest {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    {u v q U V Q : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hV : v ≤ V) (hU : u ≤ U) (hUV : V ≤ U) (hQ : q ≤ Q) (hQ' : Q ≤ 1) :
    largestMaximizer (fun e => Q*p (e+U) + (1-Q)*p (e+V) - γ*e) ≤
    largestMaximizer (fun e => q*p (e+u) + (1-q)*p (e+v) - γ*e) := by
  have A := best hp hv hu hq hq'
  have B := best hp (hv.trans hV) hUV (hq.trans hQ) hQ'
  by_contra! h
  apply h.not_ge
  refine A.2 ⟨B.1.1, fun z hz => (A.1.2 z hz).trans ?_⟩
  have i := increments hp A.1.1 h.le (hv.trans hu) hU
  have j := increments hp A.1.1 h.le hv hV
  have k := increments hp A.1.1 h.le hv hu
  linarith only [B.1.2 _ A.1.1, mul_le_mul_of_nonneg_left i (hq.trans hQ),
    mul_le_mul_of_nonneg_left j (sub_nonneg.2 hQ'), mul_le_mul_of_nonneg_left k (sub_nonneg.2 hQ)]

private lemma weights {q v : ℝ} (hv : 1/2 ≤ v) (hv' : v ≤ 1) (hq : q ∈ Icc (0:ℝ) 1) (s : ℝ) :
    0 ≤ sigA (fun _ => v) q s ∧ 0 ≤ sig0 (fun _ => v) q s ∧
    postA (fun _ => v) q s ∈ Icc (0:ℝ) 1 ∧ post0 (fun _ => v) q s ∈ Icc (0:ℝ) 1 := by
  have pos : 0 ≤ v := by linarith
  have a := mul_nonneg hq.1 pos
  have b := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hv')
  have c := mul_nonneg hq.1 (sub_nonneg.mpr hv')
  have d := mul_nonneg (sub_nonneg.mpr hq.2) pos
  have sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : x / (x+y) ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg hx (add_nonneg hx hy), ?_⟩
    rcases (add_nonneg hx hy).eq_or_lt with h|h
    · rw [← h, div_zero]; norm_num
    · exact (div_le_iff₀ h).mpr (by linarith)
  exact ⟨add_nonneg a b, add_nonneg c d, sub a b, sub c d⟩

private lemma skill {p : ℝ → ℝ} {γ v a q : ℝ} (hp : IsProductionFn p γ)
    (hv : 1/2 ≤ v) (hv' : v ≤ 1) (ha : 0 ≤ a) (hq : q ∈ Icc (0:ℝ) 1) :
    AntitoneOn (fun s => effortV p γ (fun _ => v) s a q) (Ici 0) := by
  intro s hs t ht hst
  obtain ⟨u,w,A,B⟩ := weights hv hv' hq s
  have c (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : effort p (fun s a => s+a) γ t a r ≤
      effort p (fun s a => s+a) γ s a r := by
    exact compareBest hp (add_nonneg hs le_rfl) (add_le_add_right ha s) hr.1 hr.2
      (add_le_add_left hst _) (add_le_add_left hst _) (add_le_add_right ha t) le_rfl hr.2
  exact add_le_add (mul_le_mul_of_nonneg_left (c _ A) u) (mul_le_mul_of_nonneg_left (c _ B) w)

theorem solution (p : ℝ → ℝ) (γ v0 : ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ)
    (hv0 : 1 / 2 ≤ v0) (hv1 : v0 ≤ 1) :
    (∀ abar q, 0 ≤ abar → 0 ≤ q → q ≤ 1 →
        AntitoneOn (fun s => effortV p γ (fun _ => v0) s abar q) (Ici 0)) ∧
      (∀ s abar, 0 ≤ s → 0 ≤ abar →
        AntitoneOn (fun q => effortV p γ (fun _ => v0) s abar q) (Icc 0 1)) := by
  refine ⟨fun _ _ ha hq hq' => skill hp hv0 hv1 ha ⟨hq,hq'⟩, ?_⟩
  intro s a hs ha q hq r hr hqr
  let v := fun _ : ℝ => v0
  let e := fun u => effort p (fun s a => s+a) γ s a u
  have mono : AntitoneOn e (Icc 0 1) := by
    intro u hu w hw huw
    exact compareBest hp (add_nonneg hs le_rfl) (add_le_add_right ha s) hu.1 hu.2
      le_rfl le_rfl (add_le_add_right ha s) huw hw.2
  have hv : 0 < v0 := by linarith
  obtain ⟨u,w,A,B⟩ := weights hv0 hv1 hq s
  obtain ⟨u',w',A',B'⟩ := weights hv0 hv1 hr s
  have post (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      q*x / (q*x + (1-q)*y) ≤ r*x / (r*x + (1-r)*y) := by
    rcases hx.eq_or_lt with he | he
    · simp [← he]
    rcases hq.1.eq_or_lt with hz | hz
    · simp only [← hz, zero_mul, zero_div]
      exact div_nonneg (mul_nonneg hr.1 hx) (add_nonneg (mul_nonneg hr.1 hx)
        (mul_nonneg (sub_nonneg.2 hr.2) hy))
    apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos hz he)
      (mul_nonneg (sub_nonneg.2 hq.2) hy)) (add_pos_of_pos_of_nonneg (mul_pos (hz.trans_le hqr) he)
      (mul_nonneg (sub_nonneg.2 hr.2) hy))).2
    linarith only [mul_le_mul_of_nonneg_right hqr (mul_nonneg hx hy)]
  have ab : post0 v q s ≤ postA v q s := by
    rcases hq.1.eq_or_lt with hz | hz
    · simp [post0, postA, ← hz]
    rcases w.eq_or_lt with hw | hw
    · change 0 = q*(1-v0)+(1-q)*v0 at hw
      change q*(1-v0)/(q*(1-v0)+(1-q)*v0) ≤ _
      rw [← hw, div_zero]
      exact A.1
    have hpA := add_pos_of_pos_of_nonneg (mul_pos hz hv)
      (mul_nonneg (sub_nonneg.2 hq.2) (sub_nonneg.2 hv1))
    apply (div_le_div_iff₀ hw hpA).2
    dsimp [sig0, v]
    linarith only [mul_nonneg (mul_nonneg hq.1 (sub_nonneg.2 hq.2))
      (show 0 ≤ 2*v0-1 by linarith)]
  have hA : e (postA v r s) ≤ e (postA v q s) := mono A A' (post _ _ hv.le (sub_nonneg.2 hv1))
  have hB : e (post0 v r s) ≤ e (post0 v q s) := mono B B' (post _ _ (sub_nonneg.2 hv1) hv.le)
  have hAB : e (postA v q s) ≤ e (post0 v q s) := mono B A ab
  have hm : sigA v q s ≤ sigA v r s := by
    dsimp [sigA,v]
    linarith only [mul_nonneg (sub_nonneg.2 hqr) (show 0 ≤ 2*v0-1 by linarith)]
  have hw (t : ℝ) : sig0 v t s = 1 - sigA v t s := by unfold sigA sig0; ring
  change sigA v r s * e (postA v r s) + sig0 v r s * e (post0 v r s) ≤
    sigA v q s * e (postA v q s) + sig0 v q s * e (post0 v q s)
  refine (add_le_add (mul_le_mul_of_nonneg_left hA u') (mul_le_mul_of_nonneg_left hB w')).trans ?_
  rw [hw, hw]
  linarith only [mul_le_mul_of_nonneg_left hAB (sub_nonneg.2 hm)]
