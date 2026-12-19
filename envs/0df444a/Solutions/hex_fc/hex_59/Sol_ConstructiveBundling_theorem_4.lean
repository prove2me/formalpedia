-- Prove2me | solution 1 for ConstructiveBundling.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:24:04.906777+00:00
-- url     : https://prove2.me/submissions/c577606b-96ba-4468-9263-7ea3516c4472

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_82.hex_fa.Def_ConstructiveBundling_Mechanism
import Definitions.hex_0e.hex_d0.Def_ConstructiveBundling_Tree
import Definitions.hex_f3.hex_1d.Def_ConstructiveBundling_UpperEnvelope
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma pm (b : Bundle n) : pointMass b ∈ stdSimplex ℝ (Bundle n) := by
  constructor
  · intro i
    simp only [pointMass]
    split <;> norm_num
  · simp [pointMass]

@[simp] private lemma pmV (b : Bundle n) (t : ℝ) :
    lotteryVirtualValue L H f v (pointMass b) t = virtualValue L H f v b t := by
  simp [lotteryVirtualValue, pointMass]

private lemma emptyZero {n : ℕ} {tlo thi : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}
    (hv : IsValuation tlo thi v) {t : ℝ} (ht : t ∈ typeSpace tlo thi) :
    virtualValue tlo thi f v ∅ t = 0 := by
  have he : Set.EqOn (v ∅) (fun _ => (0 : ℝ)) (typeSpace tlo thi) := hv.1
  simp [virtualValue, hv.1 t ht, derivWithin_congr he (he ht)]

private lemma contV (hS : Standing L H f v) (b : Bundle n) :
    ContinuousOn (virtualValue L H f v b) (typeSpace L H) := by
  have hF : ContinuousOn (cdf L f) (typeSpace L H) := by
    apply (intervalIntegral.continuousOn_primitive
      (hS.1.2.1.integrableOn_Icc (μ := MeasureTheory.volume))).congr
    intro x hx
    exact intervalIntegral.integral_of_le hx.1
  exact (hS.2.1.2 b).continuousOn.sub (((continuousOn_const.sub hF).div hS.1.2.1
    (fun x hx => (hS.1.2.2.1 x hx).ne')).mul
    ((hS.2.1.2 b).continuousOn_derivWithin (uniqueDiffOn_Icc hS.1.1) le_rfl))

private lemma cdfStrict (hf : IsTypeDensity L H f) : StrictMonoOn (cdf L f) (typeSpace L H) := by
  intro x hx y hy hxy
  have hsub := Set.Icc_subset_Icc hx.1 hy.2
  have hi : ContinuousOn f (Set.Icc x y) := hf.2.1.mono hsub
  have hp := intervalIntegral.integral_pos hxy hi
    (fun t ht => (hf.2.2.1 t (hsub ⟨ht.1.le, ht.2⟩)).le)
    ⟨x, Set.left_mem_Icc.mpr hxy.le, hf.2.2.1 x hx⟩
  have hleft : ContinuousOn f (Set.Icc L x) := hf.2.1.mono (Set.Icc_subset_Icc le_rfl hx.2)
  unfold cdf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hleft.intervalIntegrable_of_Icc hx.1) (hi.intervalIntegrable_of_Icc hxy.le)]
  exact lt_add_of_pos_right _ hp

private lemma tailPos (hf : IsTypeDensity L H f) {x : ℝ} (hx : x ∈ typeSpace L H) (h : x < H) :
    0 < (1 - cdf L f x) / f x := by
  have htop : cdf L f H = 1 := hf.2.2.2
  have hp := cdfStrict hf hx (Set.right_mem_Icc.mpr hf.1.le) h
  exact div_pos (sub_pos.mpr (hp.trans_eq htop)) (hf.2.2.1 x hx)

private lemma signMono : Monotone Real.sign := by
  intro x y h
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hy]
    · norm_num
    · rw [Real.sign_of_pos hy]; norm_num
  · rcases h.eq_or_lt with rfl | hy
    · exact le_rfl
    · rw [Real.sign_of_pos hy]; norm_num
  · rw [Real.sign_of_pos hx, Real.sign_of_pos (hx.trans_le h)]

private lemma signLe {a b : ℝ} : Real.sign (a - b) ≤ 0 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! h'
    rw [Real.sign_of_pos (sub_pos.mpr h')] at h
    norm_num at h
  · intro h
    simpa using signMono (sub_nonpos.mpr h)

open MeasureTheory Filter Topology
open scoped NNReal

private lemma utilityAC (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) :
    AbsolutelyContinuousOnInterval (fun t => lotteryValue v (a t) t - p t) L H := by
  choose K hK using fun b => (hS.2.1.2 b).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  obtain ⟨b, _, hb⟩ := Finset.univ.exists_max_image K Finset.univ_nonempty
  let U := fun t => lotteryValue v (a t) t - p t
  have diff (x y : ℝ) (hx : x ∈ typeSpace L H) (hy : y ∈ typeSpace L H) :
      U x - U y ≤ (K b : ℝ) * dist x y := by
    calc
      U x - U y ≤ lotteryValue v (a x) x - lotteryValue v (a x) y := by
        dsimp only [U]
        linarith only [hi y hy x hx]
      _ ≤ ∑ j, a x j * ((K b : ℝ) * dist x y) := by
        unfold lotteryValue
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ ((ha.2.2 x hx).1 j)
        calc
          _ ≤ dist (v j x) (v j y) := by rw [Real.dist_eq]; exact le_abs_self _
          _ ≤ (K j : ℝ) * dist x y := lipschitzOnWith_iff_dist_le_mul.mp (hK j) x hx y hy
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb j (Finset.mem_univ _)) dist_nonneg
      _ = _ := by rw [← Finset.sum_mul, (ha.2.2 x hx).2, one_mul]
  have hLip : LipschitzOnWith (K b) U (Set.uIcc L H) := by
    rw [Set.uIcc_of_le hS.1.1.le]
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, abs_le]
    have h := diff y x hy hx
    rw [dist_comm] at h
    exact ⟨by linarith, diff x y hx hy⟩
  exact hLip.absolutelyContinuousOnInterval

private lemma envelope (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g volume L H ∧
      (∫ t in L..H, g t) = lotteryValue v (a L) L - p L ∧
      ∀ᵐ t, t ∈ Set.uIoc L H → p t * f t + g t = lotteryVirtualValue L H f v (a t) t * f t := by
  let U := fun t => lotteryValue v (a t) t - p t
  let P := fun t => (cdf L f t - 1) * U t
  have hU : AbsolutelyContinuousOnInterval U L H := utilityAC hS ha hi
  have hfi : IntervalIntegrable f volume L H := hS.1.2.1.intervalIntegrable_of_Icc hS.1.1.le
  have hF : AbsolutelyContinuousOnInterval (cdf L f) L H :=
    hfi.absolutelyContinuousOnInterval_intervalIntegral (c := L) (by simp)
  have hOne : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) L H :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hP : AbsolutelyContinuousOnInterval P L H := (hF.sub hOne).mul hU
  refine ⟨deriv P, hP.intervalIntegrable_deriv, ?_, ?_⟩
  · have htop : cdf L f H = 1 := hS.1.2.2.2
    have hlow : cdf L f L = 0 := intervalIntegral.integral_same
    rw [hP.integral_deriv_eq_sub]
    simp [P, htop, hlow, U]
  filter_upwards [hU.ae_differentiableAt, hfi.ae_hasDerivAt_integral,
    (show ∀ᵐ x : ℝ, x ≠ H by rw [ae_iff]; simp)] with t hu hf ht hmem
  have hm := Set.uIoc_subset_uIcc hmem
  specialize hu hm
  have hdF : HasDerivAt (cdf L f) (f t) t := hf hm L (by simp)
  rw [Set.uIoc_of_le hS.1.1.le] at hmem
  have htT : t ∈ typeSpace L H := ⟨hmem.1.le, hmem.2⟩
  have hT : typeSpace L H ∈ 𝓝 t := Icc_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 ht)
  let D := fun b => derivWithin (v b) (typeSpace L H) t
  have hval : HasDerivAt (fun s => lotteryValue v (a t) s) (∑ b, a t b * D b) t := by
    exact HasDerivAt.fun_sum (A := fun b s => a t b * v b s) (fun b _ =>
      (((hS.2.1.2 b).differentiableOn one_ne_zero t htT).hasDerivWithinAt.hasDerivAt hT).const_mul (a t b))
  have hmin : IsLocalMin (fun s => U s - (lotteryValue v (a t) s - p t)) t := by
    filter_upwards [hT] with s hs
    dsimp only [U]
    linarith only [hi s hs t htT]
  have he := (hu.hasDerivAt.sub (hval.sub_const (p t))).deriv
  have hd : deriv U t = ∑ b, a t b * D b := by
    have hz := hmin.deriv_eq_zero
    exact sub_eq_zero.mp (he.symm.trans hz)
  have hp : deriv P t = f t * U t + (cdf L f t - 1) * deriv U t :=
    ((hdF.sub_const 1).mul hu.hasDerivAt).deriv
  rw [hp, hd]
  have hx : lotteryVirtualValue L H f v (a t) t = lotteryValue v (a t) t -
      (1 - cdf L f t) / f t * ∑ b, a t b * D b := by
    unfold lotteryVirtualValue lotteryValue virtualValue D
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hx]
  dsimp only [U]
  have hne := (hS.1.2.2.1 t htT).ne'
  field_simp; ring

private lemma weightedBound {a g : Bundle n → ℝ} {x : ℝ}
    (ha : a ∈ stdSimplex ℝ (Bundle n)) (h : ∀ b, g b ≤ x) :
    (∑ b, a b * g b) ≤ x := by
  calc
    _ ≤ ∑ b, a b * x := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (ha.1 b)
    _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]

private lemma payInt (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) :
    IntervalIntegrable (fun t => p t * f t) volume L H := by
  let U := fun t => lotteryValue v (a t) t - p t
  have hU : ContinuousOn U (typeSpace L H) := by
    simpa only [Set.uIcc_of_le hS.1.1.le] using (utilityAC hS ha hi).continuousOn
  let B := fun t => ∑ b, |v b t|
  have hB : ContinuousOn B (typeSpace L H) := continuousOn_finsetSum _ fun b _ => (hS.2.1.2 b).continuousOn.abs
  have hpay : IntegrableOn p (typeSpace L H) := by
    refine ((hB.add hU.abs).integrableOn_Icc (μ := volume)).mono'
      ha.2.1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hval : |lotteryValue v (a t) t| ≤ B t := by
      unfold lotteryValue
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      simp only [abs_mul, abs_of_nonneg ((ha.2.2 t ht).1 _)]
      exact weightedBound ((ha.2.2 t ht)) (g := fun b => |v b t|)
        (fun b => Finset.single_le_sum (f := fun b => |v b t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b))
    rw [Real.norm_eq_abs]
    calc
      _ = |lotteryValue v (a t) t - U t| := by simp [U]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add_left hval _)
  have hi' : IntervalIntegrable p volume L H :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS.1.1.le).mpr hpay
  exact hi'.mul_continuousOn (by rw [Set.uIcc_of_le hS.1.1.le]; exact hS.1.2.1)

private def Regular (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) : Prop :=
  ∀ b c, (∃ t ∈ typeSpace L H, IsVirtualMaximizer L H f v b t) →
    (∃ t ∈ typeSpace L H, IsVirtualMaximizer L H f v c t) →
    SingleCrossingOn (fun t => virtualValue L H f v b t - virtualValue L H f v c t) (typeSpace L H) ∧
      MonotonicOn (fun t => v b t - v c t) (typeSpace L H)

private lemma vvTop (hS : Standing L H f v) (b : Bundle n) : virtualValue L H f v b H = v b H := by
  have htop : cdf L f H = 1 := hS.1.2.2.2
  simp [virtualValue, htop]

private lemma increasing (hS : Standing L H f v) (hr : Regular L H f v)
    {x y : ℝ} (hx : x ∈ typeSpace L H) (hy : y ∈ typeSpace L H) (hxy : x ≤ y)
    {b c : Bundle n} (hb : IsVirtualMaximizer L H f v b x) (hc : IsVirtualMaximizer L H f v c y)
    (htie : IsVirtualMaximizer L H f v b y → v b H - v b L ≤ v c H - v c L) :
    MonotoneOn (fun t => v c t - v b t) (typeSpace L H) := by
  obtain ⟨hsc, hv⟩ := hr c b ⟨y, hy, hc⟩ ⟨x, hx, hb⟩
  rcases hv with h | h
  · exact h
  have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : H ∈ typeSpace L H := Set.right_mem_Icc.mpr hS.1.1.le
  by_cases he : v b H - v b L ≤ v c H - v c L
  · intro s hs t ht _
    have h1 := h hl hs hs.1
    have h2 := h ht hh ht.2
    dsimp only at h1 h2 ⊢
    linarith
  have hp : virtualValue L H f v b y < virtualValue L H f v c y := by
    by_contra! hn
    exact he (htie fun d => (hc d).trans hn)
  have hp' : v b H < v c H := by
    have hsign := Real.sign_of_pos (sub_pos.mpr hp)
    rcases hsc with hsc | hsc
    · have hle := hsc hy hh hy.2
      dsimp only at hle
      rw [hsign, vvTop hS, vvTop hS] at hle
      by_contra! hn
      linarith [signLe.mpr hn]
    · have hle := hsc hx hy hxy
      dsimp only at hle
      rw [hsign] at hle
      linarith [signLe.mpr (hb c)]
  have hd : derivWithin (v c - v b) (typeSpace L H) x ≤ 0 := h.derivWithin_nonpos
  rw [derivWithin_sub ((hS.2.1.2 c).differentiableOn one_ne_zero x hx)
    ((hS.2.1.2 b).differentiableOn one_ne_zero x hx)] at hd
  have hxH : x < H := lt_of_le_of_ne hx.2 (by
    intro e
    have hx' := hb c
    rw [e, vvTop hS, vvTop hS] at hx'
    exact not_lt.mpr hx' hp')
  have hde := mul_nonpos_of_nonneg_of_nonpos (tailPos hS.1 hx hxH).le hd
  have hbx := hb c
  unfold virtualValue at hbx
  have hval := h hx hh hx.2
  dsimp only at hval
  exfalso
  linarith

private lemma selector (hS : Standing L H f v) (hr : Regular L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M) :
    ∃ r : ℝ → Bundle n, (∀ t ∈ typeSpace L H, r t ∈ M ∧ IsVirtualMaximizer L H f v (r t) t) ∧
      (∀ x ∈ typeSpace L H, ∀ y ∈ typeSpace L H, x ≤ y →
        MonotoneOn (fun s => v (r y) s - v (r x) s) (typeSpace L H)) ∧
      ∀ b, MeasurableSet {t | t ∈ typeSpace L H ∧ r t = b} := by
  classical
  let T := typeSpace L H
  let rank := fun b => v b H - v b L
  have ex (t : ℝ) : ∃ b, t ∈ T → b ∈ M ∧ IsVirtualMaximizer L H f v b t ∧
      ∀ c ∈ M, IsVirtualMaximizer L H f v c t → rank c ≤ rank b := by
    by_cases ht : t ∈ T
    · let W := M.filter (fun b => IsVirtualMaximizer L H f v b t)
      obtain ⟨d, hd, hmax⟩ := hm t ht
      obtain ⟨b, hb, hbest⟩ := W.exists_max_image rank ⟨d, Finset.mem_filter.mpr ⟨hd, hmax⟩⟩
      obtain ⟨hbM, hmax'⟩ := Finset.mem_filter.mp hb
      exact ⟨b, fun _ => ⟨hbM, hmax', fun c hc hcm => hbest c (Finset.mem_filter.mpr ⟨hc, hcm⟩)⟩⟩
    exact ⟨∅, fun h => (ht h).elim⟩
  choose r hr' using ex
  have hm' (x : ℝ) (hx : x ∈ T) (y : ℝ) (hy : y ∈ T) (hxy : x ≤ y) :
      MonotoneOn (fun s => v (r y) s - v (r x) s) T :=
    increasing hS hr hx hy hxy (hr' x hx).2.1 (hr' y hy).2.1 ((hr' y hy).2.2 _ (hr' x hx).1)
  refine ⟨r, fun t ht => ⟨(hr' t ht).1, (hr' t ht).2.1⟩, hm', ?_⟩
  intro b
  apply Set.OrdConnected.measurableSet
  constructor
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ t ht
  have ht' : t ∈ T := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  refine ⟨ht', ?_⟩
  have h1 := hm' x hx t ht' ht.1
  have h2 := hm' t ht' y hy ht.2
  rw [ex] at h1
  rw [ey] at h2
  have eq : Set.EqOn (v (r t) - v b) (fun _ => v (r t) t - v b t) T := by
    intro u hu
    change v (r t) u - v b u = v (r t) t - v b t
    rcases le_total u t with h | h
    · have hp := h1 hu ht' h
      have hq := h2 hu ht' h
      dsimp only at hp hq
      linarith
    · have hp := h1 ht' hu h
      have hq := h2 ht' hu h
      dsimp only at hp hq
      linarith
  have vf (s : ℝ) (hs : s ∈ T) : virtualValue L H f v (r t) s - virtualValue L H f v b s =
      v (r t) t - v b t := by
    have hd := derivWithin_congr eq (eq hs)
    rw [derivWithin_sub ((hS.2.1.2 _).differentiableOn one_ne_zero s hs)
      ((hS.2.1.2 _).differentiableOn one_ne_zero s hs)] at hd
    simp [sub_eq_zero] at hd
    have hu := eq hs
    unfold virtualValue
    rw [show derivWithin (v (r t)) (typeSpace L H) s = derivWithin (v b) (typeSpace L H) s from hd]
    simpa [sub_sub_sub_cancel_right] using hu
  have hb := (hr' x hx).2.1
  rw [ex] at hb
  by_contra hn
  obtain ⟨s, hs, he⟩ := hS.2.2.1 _ _ hn
  apply he
  linarith only [vf s hs, vf x hx, vf t ht', hb (r t), (hr' t ht').2.1 b]

private lemma implement (hS : Standing L H f v) (hr : Regular L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M) :
    ∃ (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ),
      IsMechanism L H a p ∧ IsIC L H v a p ∧ IsIR L H v a p ∧
      lotteryValue v (a L) L - p L = 0 ∧
      ∀ t ∈ typeSpace L H, ∃ b ∈ M, a t = pointMass b ∧ IsVirtualMaximizer L H f v b t := by
  classical
  obtain ⟨r, hr', hmono, hmeas⟩ := selector hS hr hm
  let T := typeSpace L H
  let E := fun b => {t | t ∈ T ∧ r t = b}
  let D := fun b => derivWithin (v b) T
  have hD (b : Bundle n) : ContinuousOn (D b) T :=
    (hS.2.1.2 b).continuousOn_derivWithin (uniqueDiffOn_Icc hS.1.1) le_rfl
  let G := fun t => D (r t) t
  have hint : IntegrableOn G T := by
    have hsum : IntegrableOn (fun t => ∑ b, (E b).indicator (D b) t) T :=
      integrable_finsetSum _ (fun b _ => ((hD b).integrableOn_Icc (μ := volume)).indicator (hmeas b))
    apply hsum.congr_fun _ measurableSet_Icc
    intro t ht
    simp [G, E, Set.indicator, ht, eq_comm]
  let U := fun t => ∫ s in L..t, G s
  have hU : ContinuousOn U T := (intervalIntegral.continuousOn_primitive hint).congr
    (fun t ht => intervalIntegral.integral_of_le ht.1)
  have hdiff (x y : ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≤ y) :
      v (r x) y - v (r x) x ≤ U y - U x ∧ U y - U x ≤ v (r y) y - v (r y) x := by
    have sub := Set.Icc_subset_Icc hx.1 hy.2
    have hi : IntervalIntegrable G volume x y := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hint.mono_set sub)
    have hl : IntervalIntegrable G volume L x := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hint.mono_set (Set.Icc_subset_Icc le_rfl hx.2))
    have hd (b : Bundle n) : IntervalIntegrable (D b) volume x y :=
      ((hD b).mono sub).intervalIntegrable_of_Icc hxy
    have hFTC (b : Bundle n) : (∫ t in x..y, D b t) = v b y - v b x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        ((hS.2.1.2 b).continuousOn.mono sub) _ (hd b)
      intro t ht
      exact ((hS.2.1.2 b).differentiableOn one_ne_zero t (sub (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) sub)
    have hbound (s : ℝ) (hs : s ∈ T) (t : ℝ) (ht : t ∈ T) (hst : s ≤ t) (u : ℝ) (hu : u ∈ T) :
        D (r s) u ≤ D (r t) u := by
      have h : 0 ≤ derivWithin (v (r t) - v (r s)) T u :=
        (hmono s hs t ht hst).derivWithin_nonneg
      rw [derivWithin_sub ((hS.2.1.2 _).differentiableOn one_ne_zero u hu)
        ((hS.2.1.2 _).differentiableOn one_ne_zero u hu)] at h
      exact sub_nonneg.mp h
    have hInt : U y - U x = ∫ s in x..y, G s := by
      unfold U
      rw [← intervalIntegral.integral_add_adjacent_intervals hl hi]; ring
    rw [hInt, ← hFTC, ← hFTC]
    exact ⟨intervalIntegral.integral_mono_on hxy (hd _) hi fun t ht => hbound x hx t (sub ht) ht.1 t (sub ht),
      intervalIntegral.integral_mono_on hxy hi (hd _) fun t ht => hbound t (sub ht) y hy ht.2 t (sub ht)⟩
  let a := fun t b => (E b).indicator (fun _ => (1 : ℝ)) t
  let p := fun t => ∑ b, (E b).indicator (fun s => v b s - U s) t
  have ha (t : ℝ) (ht : t ∈ T) : a t = pointMass (r t) := by
    funext b
    simp [a, E, Set.indicator, ht, pointMass, eq_comm]
  have hp (t : ℝ) (ht : t ∈ T) : p t = v (r t) t - U t := by
    simp [p, E, Set.indicator, ht, eq_comm]
  have hmec : IsMechanism L H a p := by
    refine ⟨measurable_pi_lambda _ (fun b => measurable_const.indicator (hmeas b)), ?_,
      fun t ht => (ha t ht).symm ▸ pm (r t)⟩
    apply Finset.measurable_fun_sum
    intro b _
    have hcont := ((hS.2.1.2 b).continuousOn.sub hU).mono
      (show E b ⊆ T from fun _ h => h.1)
    rw [← Set.piecewise_eq_indicator]
    exact hcont.measurable_piecewise continuous_zero.continuousOn (hmeas b)
  have he (t : ℝ) (ht : t ∈ T) (s : ℝ) : lotteryValue v (a t) s = v (r t) s := by
    rw [ha t ht]
    simp [lotteryValue, pointMass]
  have hic : IsIC L H v a p := by
    intro t ht s hs
    rw [he s hs, he t ht, hp t ht, hp s hs]
    rcases le_total s t with h | h
    · linarith only [(hdiff s t hs ht h).1]
    · linarith only [(hdiff t s ht hs h).2]
  have hl : L ∈ T := Set.left_mem_Icc.mpr hS.1.1.le
  have hzero : U L = 0 := intervalIntegral.integral_same
  have hbot : r L = ∅ := by
    by_contra hn
    have h := (hr' L hl).2 ∅
    rw [emptyZero hS.2.1 hl] at h
    exact not_lt.mpr h (hS.2.2.2 _ hn)
  refine ⟨a, p, hmec, hic, ?_, ?_, fun t ht => ⟨r t, (hr' t ht).1, ha t ht, (hr' t ht).2⟩⟩
  · intro t ht
    have h := hic t ht L hl
    rw [he L hl, hp L hl, hbot, hS.2.1.1 t ht, hS.2.1.1 L hl, hzero] at h
    simpa using h
  · rw [he L hl, hp L hl, hzero]; ring

private lemma revenueBound (hS : Standing L H f v) {a : ℝ → Bundle n → ℝ} {p : ℝ → ℝ}
    (ha : IsMechanism L H a p) (hi : IsIC L H v a p) (hir : IsIR L H v a p)
    {B : ℝ → ℝ} (hc : ContinuousOn B (typeSpace L H))
    (hB : ∀ t ∈ typeSpace L H, lotteryVirtualValue L H f v (a t) t ≤ B t) :
    revenue L H f p ≤ ∫ t in L..H, B t * f t := by
  obtain ⟨g, hg, he, heq⟩ := envelope hS ha hi
  have hp := payInt hS ha hi
  have hle : (∫ t in L..H, p t * f t + g t) ≤ ∫ t in L..H, B t * f t := by
    refine intervalIntegral.integral_mono_ae_restrict hS.1.1.le (hp.add hg)
      ((hc.mul hS.1.2.1).intervalIntegrable_of_Icc hS.1.1.le) ?_
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [heq, (show ∀ᵐ t : ℝ, t ≠ L by rw [ae_iff]; simp)] with t ht hn hmem
    change p t * f t + g t ≤ B t * f t
    rw [ht (by rw [Set.uIoc_of_le hS.1.1.le]; exact ⟨lt_of_le_of_ne hmem.1 hn.symm, hmem.2⟩)]
    exact mul_le_mul_of_nonneg_right (hB t hmem) (hS.1.2.2.1 t hmem).le
  rw [intervalIntegral.integral_add hp hg, he] at hle
  exact (le_add_of_nonneg_right (hir L (Set.left_mem_Icc.mpr hS.1.1.le))).trans hle

private noncomputable def best (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ)
    (M : Finset (Bundle n)) (hne : M.Nonempty) (t : ℝ) :=
  M.sup' hne fun b => virtualValue L H f v b t

private lemma bestCont (hS : Standing L H f v) (M : Finset (Bundle n)) (hne : M.Nonempty) :
    ContinuousOn (best L H f v M hne) (typeSpace L H) :=
  ContinuousOn.finset_sup'_apply hne (fun b _ => contV hS b)

private lemma achieve (hS : Standing L H f v) (hr : Regular L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M) :
    ∃ (a : ℝ → Bundle n → ℝ) (p : ℝ → ℝ), IsOptimalMechanism L H f v a p ∧
      (∀ t ∈ typeSpace L H, ∃ b ∈ M, a t = pointMass b) ∧
      revenue L H f p = ∫ t in L..H, best L H f v Finset.univ Finset.univ_nonempty t * f t := by
  obtain ⟨a, p, ha, hi, hir, hzero, hmax⟩ := implement hS hr hm
  let B := best L H f v Finset.univ Finset.univ_nonempty
  obtain ⟨g, hg, he, heq⟩ := envelope hS ha hi
  have hrev : revenue L H f p = ∫ t in L..H, B t * f t := by
    have h : (∫ t in L..H, p t * f t + g t) = ∫ t in L..H, B t * f t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [heq] with t ht hmem
      rw [ht hmem]
      have ht' := Set.uIoc_subset_uIcc hmem
      rw [Set.uIcc_of_le hS.1.1.le] at ht'
      obtain ⟨b, _, hb, htop⟩ := hmax t ht'
      rw [hb, pmV]
      have he' : virtualValue L H f v b t = B t := le_antisymm
        (Finset.le_sup' (fun i => virtualValue L H f v i t) (Finset.mem_univ b))
        ((Finset.sup'_le_iff _ _).mpr fun i _ => htop i)
      rw [he']
    rw [intervalIntegral.integral_add (payInt hS ha hi) hg, he, hzero, add_zero] at h
    exact h
  refine ⟨a, p, ⟨⟨ha, hi, hir⟩, ?_⟩, ?_, hrev⟩
  · intro a' p' ha' hi' hir'
    rw [hrev]
    apply revenueBound hS ha' hi' hir' (bestCont hS _ _)
    intro t ht
    exact weightedBound (ha'.2.2 t ht) (g := fun b => virtualValue L H f v b t)
      (fun b => Finset.le_sup' (fun i => virtualValue L H f v i t) (Finset.mem_univ b))
  · intro t ht
    obtain ⟨b, hb, h, _⟩ := hmax t ht
    exact ⟨b, hb, h⟩

private lemma menuIff (hS : Standing L H f v) (hr : Regular L H f v)
    (M : Finset (Bundle n)) : IsOptimalMenuMP L H f v M ↔ IsOptimalMenuUE L H f v M := by
  constructor
  · rintro ⟨a, p, ⟨⟨ha, hi, hir⟩, hopt⟩, hmenu⟩
    have hu : IsOptimalMenuUE L H f v Finset.univ := by
      intro t _
      obtain ⟨b, hb, hmax⟩ := Finset.univ.exists_max_image
        (fun b => virtualValue L H f v b t) Finset.univ_nonempty
      exact ⟨b, hb, fun i => hmax i (Finset.mem_univ _)⟩
    obtain ⟨a', p', ⟨⟨ha', hi', hir'⟩, _⟩, _, hrev⟩ := achieve hS hr hu
    have hle := hopt a' p' ha' hi' hir'
    rw [hrev] at hle
    obtain ⟨d, hd, _⟩ := hmenu L (Set.left_mem_Icc.mpr hS.1.1.le)
    have hne : M.Nonempty := ⟨d, hd⟩
    have hb := revenueBound hS ha hi hir (bestCont hS M hne) (fun t ht => by
      obtain ⟨b, hbm, he⟩ := hmenu t ht
      rw [he, pmV]
      exact Finset.le_sup' (fun i => virtualValue L H f v i t) hbm)
    intro t ht
    by_contra! hn
    apply not_lt.mpr (hle.trans hb)
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hS.1.1
      ((bestCont hS M hne).mul hS.1.2.1) ((bestCont hS _ _).mul hS.1.2.1) ?_ ?_
    · intro x hx
      apply mul_le_mul_of_nonneg_right _ (hS.1.2.2.1 x ⟨hx.1.le, hx.2⟩).le
      exact (Finset.sup'_le_iff _ _).mpr fun i _ =>
        Finset.le_sup' (fun j => virtualValue L H f v j x) (Finset.mem_univ i)
    · obtain ⟨b, hm, hmax⟩ := M.exists_max_image (fun i => virtualValue L H f v i t) hne
      have hnot := hn b hm
      unfold IsVirtualMaximizer at hnot
      push Not at hnot
      obtain ⟨i, hlt⟩ := hnot
      refine ⟨t, ht, mul_lt_mul_of_pos_right ?_ (hS.1.2.2.1 _ ht)⟩
      exact ((Finset.sup'_le_iff _ _).mpr hmax).trans_lt
        (hlt.trans_le (Finset.le_sup' (fun j => virtualValue L H f v j t) (Finset.mem_univ i)))
  · intro hm
    obtain ⟨a, p, hopt, ha, _⟩ := achieve hS hr hm
    exact ⟨a, p, hopt, ha⟩

private lemma minimalIff (hS : Standing L H f v) (hr : Regular L H f v)
    (M : Finset (Bundle n)) : IsMinimalOptimalMenuMP L H f v M ↔ IsMinimalOptimalMenuUE L H f v M := by
  simp only [IsMinimalOptimalMenuMP, IsMinimalOptimalMenuUE, menuIff hS hr]

private lemma mixV (a d : Bundle n → ℝ) (p q t : ℝ) :
    lotteryVirtualValue L H f v (p • a + q • d) t =
      p * lotteryVirtualValue L H f v a t + q * lotteryVirtualValue L H f v d t := by
  simp [lotteryVirtualValue, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

private lemma ends {a b : ℝ → ℝ} (h : SingleCrossingOn (fun t => a t - b t) (typeSpace L H))
    (hl : a L ≤ b L) (hh : a H ≤ b H) {t : ℝ} (ht : t ∈ typeSpace L H) : a t ≤ b t := by
  apply signLe.mp
  rcases h with h | h
  · exact (h ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2).trans (signLe.mpr hh)
  · exact (h (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1).trans (signLe.mpr hl)

private lemma bundleSC (h : Assumption2 L H f v) (b : Bundle n)
    (a : Bundle n → ℝ) (ha : a ∈ stdSimplex ℝ (Bundle n)) :
    SingleCrossingOn (fun t => virtualValue L H f v b t - lotteryVirtualValue L H f v a t)
      (typeSpace L H) := by
  simpa only [pmV] using h _ (pm b) _ ha

private lemma pairMix {b c d : Bundle n} (hbc : c ≠ b) (hdc : c ≠ d)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p + q = 1)
    (h : ∀ t ∈ typeSpace L H, virtualValue L H f v c t ≤
      p * virtualValue L H f v b t + q * virtualValue L H f v d t) :
    VeryWeaklyDominatedBy L H f v {b, d} (pointMass c) := by
  refine ⟨_, convex_stdSimplex ℝ _ (pm b) (pm d) hp hq hs, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [pointMass, hi.1, hi.2]
  · intro he
    have hh := congrFun he c
    simp [pointMass, hbc, hdc] at hh
  · intro t ht
    simpa only [pmV, mixV] using h t ht

private lemma bothBeat {b c d : Bundle n} (hbc : c ≠ b) (hdc : c ≠ d)
    (hsc : ∀ a ∈ stdSimplex ℝ (Bundle n), SingleCrossingOn
      (fun t => virtualValue L H f v c t - lotteryVirtualValue L H f v a t) (typeSpace L H))
    (hl : virtualValue L H f v c L ≤ virtualValue L H f v b L)
    (hh : virtualValue L H f v c H ≤ virtualValue L H f v d H)
    {t : ℝ} (ht : t ∈ typeSpace L H)
    (hb : virtualValue L H f v c t ≤ virtualValue L H f v b t)
    (hd : virtualValue L H f v c t ≤ virtualValue L H f v d t) :
    VeryWeaklyDominatedBy L H f v {b, d} (pointMass c) := by
  let F := virtualValue L H f v
  let A := F b L - F c L
  let B := F c H - F b H
  let C := F c L - F d L
  let D := F d H - F c H
  have ha : 0 ≤ A := sub_nonneg.mpr hl
  have hd' : 0 ≤ D := sub_nonneg.mpr hh
  by_cases hB : F c H ≤ F b H
  · apply pairMix hbc hdc 1 0 zero_le_one le_rfl (by norm_num)
    have h := hsc _ (pm b)
    simp only [pmV] at h
    intro s hs
    simpa using ends h hl hB hs
  by_cases hC : F c L ≤ F d L
  · apply pairMix hbc hdc 0 1 le_rfl zero_le_one (by norm_num)
    have h := hsc _ (pm d)
    simp only [pmV] at h
    intro s hs
    simpa using ends h hC hh hs
  have hbp : 0 < B := sub_pos.mpr (lt_of_not_ge hB)
  have hcp : 0 < C := sub_pos.mpr (lt_of_not_ge hC)
  let p := (C + D) / (A + B + (C + D))
  let q := (A + B) / (A + B + (C + D))
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have he : p + q = 1 := by unfold p q; field_simp <;> ring
  have heq : p * (A + B) = q * (C + D) := by unfold p q; ring
  let G := fun s => p * F b s + q * F d s
  have eq : F c L - G L = F c H - G H := by
    dsimp only [G]
    dsimp only [A, B, C, D] at heq
    linarith only [heq, congrArg (fun r => r * F c L) he, congrArg (fun r => r * F c H) he]
  have hsc' := hsc _ (convex_stdSimplex ℝ _ (pm b) (pm d) hp hq he)
  simp only [mixV, pmV] at hsc'
  change SingleCrossingOn (fun s => F c s - G s) _ at hsc'
  have hmid : F c t ≤ G t := by
    dsimp only [G, F]
    linarith only [mul_le_mul_of_nonneg_left hb hp, mul_le_mul_of_nonneg_left hd hq,
      congrArg (fun r => r * virtualValue L H f v c t) he]
  have hleft : F c L ≤ G L := by
    apply signLe.mp
    rcases hsc' with h | h
    · exact le_trans (h (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1) (signLe.mpr hmid)
    · rw [eq]
      exact le_trans (h ht (Set.right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2) (signLe.mpr hmid)
  apply pairMix hbc hdc p q hp hq he
  exact fun s hs => ends hsc' hleft (by linarith only [eq, hleft]) hs

private lemma coverMix (hS : Standing L H f v) (M : Finset (Bundle n)) (c : Bundle n)
    (hsc : ∀ a ∈ stdSimplex ℝ (Bundle n), SingleCrossingOn
      (fun t => virtualValue L H f v c t - lotteryVirtualValue L H f v a t) (typeSpace L H))
    (hc : ∀ t ∈ typeSpace L H, ∃ b ∈ M, b ≠ c ∧ virtualValue L H f v c t ≤ virtualValue L H f v b t) :
    VeryWeaklyDominatedBy L H f v M (pointMass c) := by
  classical
  let F := virtualValue L H f v
  let T := typeSpace L H
  let winners := fun s => M.filter fun b => b ≠ c ∧ F c s ≤ F b s
  let R := fun b => {t | t ∈ T ∧ F c t ≤ F b t}
  let U := fun s => ⋃ b ∈ winners s, R b
  have hcl (s : ℝ) : IsClosed (U s) := by
    exact isClosed_biUnion_finset (fun b _ => isClosed_Icc.isClosed_le (contV hS c) (contV hS b))
  have hin (s : ℝ) (hs : s ∈ T) : (T ∩ U s).Nonempty := by
    obtain ⟨b, hb, hne, he⟩ := hc s hs
    exact ⟨s, hs, Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hne, he⟩, hs, he⟩⟩
  have hl : L ∈ T := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : H ∈ T := Set.right_mem_Icc.mpr hS.1.1.le
  have hcov : T ⊆ U L ∪ U H := by
    intro t ht
    obtain ⟨b, hb, hne, he⟩ := hc t ht
    have hs := hsc _ (pm b)
    simp only [pmV] at hs
    rcases hs with h | h
    · have e := signLe.mp ((h hl ht ht.1).trans (signLe.mpr he))
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hne, e⟩, ht, he⟩)
    · have e := signLe.mp ((h ht hh ht.2).trans (signLe.mpr he))
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hne, e⟩, ht, he⟩)
  obtain ⟨t, ht, htL, htH⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc _ _
    (hcl L) (hcl H) hcov (hin L hl) (hin H hh)
  obtain ⟨b, hb, _, heb⟩ := Set.mem_iUnion₂.mp htL
  obtain ⟨d, hd, _, hed⟩ := Set.mem_iUnion₂.mp htH
  obtain ⟨hbM, hbc, hbL⟩ := Finset.mem_filter.mp hb
  obtain ⟨hdM, hdc, hdH⟩ := Finset.mem_filter.mp hd
  obtain ⟨a, ha, hs, hne, hdom⟩ := bothBeat hbc.symm hdc.symm hsc hbL hdH ht heb hed
  refine ⟨a, ha, fun i hi => hs i ?_, hne, hdom⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (rfl | rfl)
  · exact hi hbM
  · exact hi hdM

private lemma offMass {a : Bundle n → ℝ} {b : Bundle n}
    (ha : a ∈ stdSimplex ℝ (Bundle n)) (hne : a ≠ pointMass b) : ∃ i, i ≠ b ∧ 0 < a i := by
  by_contra! h
  have hz (i : Bundle n) (hi : i ≠ b) : a i = 0 := le_antisymm (h i hi) (ha.1 i)
  apply hne
  funext i
  by_cases hi : i = b
  · subst i
    have he := ha.2
    rw [Finset.sum_eq_single b (fun j _ hj => hz j hj) (by simp)] at he
    simp [pointMass, he]
  · simp [pointMass, hi, hz i hi]

private lemma domNever {b : Bundle n} (h : VeryWeaklyDominated L H f v (pointMass b)) :
    NeverStrictBestResponse L H f v b := by
  obtain ⟨a, ha, hne, hdom⟩ := h
  obtain ⟨i, hi, hp⟩ := offMass ha hne
  intro t ht
  by_contra! hn
  specialize hdom t ht
  rw [pmV] at hdom
  apply not_lt.mpr hdom
  calc
    _ < ∑ j, a j * virtualValue L H f v b t := by
      apply Finset.sum_lt_sum
      · intro j _
        apply mul_le_mul_of_nonneg_left _ (ha.1 j)
        by_cases hj : j = b
        · exact hj ▸ le_rfl
        · exact (hn j hj).le
      · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (hn i hi) hp⟩
    _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]

private lemma domIff (hS : Standing L H f v) (b : Bundle n)
    (h : ∀ a ∈ stdSimplex ℝ (Bundle n), SingleCrossingOn
      (fun t => virtualValue L H f v b t - lotteryVirtualValue L H f v a t) (typeSpace L H)) :
    NeverStrictBestResponse L H f v b ↔ VeryWeaklyDominated L H f v (pointMass b) := by
  refine ⟨fun hn => ?_, domNever⟩
  obtain ⟨a, ha, _, hne, hd⟩ := coverMix hS Finset.univ b h (fun t ht => by
    obtain ⟨i, hi, he⟩ := hn t ht
    exact ⟨i, Finset.mem_univ _, hi, he⟩)
  exact ⟨a, ha, hne, hd⟩

private lemma forced (hS : Standing L H f v) (hA : Assumption2 L H f v)
    {M : Finset (Bundle n)} (hm : IsMinimalOptimalMenuUE L H f v M)
    {b : Bundle n} (hb : b ∈ M) : ¬ VeryWeaklyDominated L H f v (pointMass b) := by
  classical
  let F := virtualValue L H f v
  have hwin : ∃ t ∈ typeSpace L H, ∀ d ∈ M, d ≠ b → F d t < F b t := by
    by_contra! hn
    apply hm.2 _ (Finset.erase_ssubset hb)
    intro t ht
    obtain ⟨i, hi, hmax⟩ := hm.1 t ht
    by_cases hib : i = b
    · subst i
      obtain ⟨d, hd, hne, hle⟩ := hn t ht
      exact ⟨d, Finset.mem_erase.mpr ⟨hne, hd⟩, fun j => (hmax j).trans hle⟩
    exact ⟨i, Finset.mem_erase.mpr ⟨hib, hi⟩, hmax⟩
  obtain ⟨t, ht, hwin⟩ := hwin
  have htop : IsVirtualMaximizer L H f v b t := by
    obtain ⟨i, hi, hmax⟩ := hm.1 t ht
    by_cases hib : i = b
    · rwa [← hib]
    exact fun j => (hmax j).trans (hwin i hi hib).le
  have tie (i : Bundle n) (hi : F b t ≤ F i t) : ∀ s ∈ typeSpace L H, F i s ≤ F b s := by
    by_cases hib : i = b
    · simp [hib]
    have hnot : i ∉ M := fun h => not_lt.mpr hi (hwin i h hib)
    obtain ⟨a, ha, hs, _, hd⟩ := coverMix hS M i (bundleSC hA i) (fun s hs => by
      obtain ⟨j, hj, hmax⟩ := hm.1 s hs
      exact ⟨j, hj, fun he => hnot (he ▸ hj), hmax i⟩)
    have he : a = pointMass b := by
      by_contra hne
      obtain ⟨j, hj, hp⟩ := offMass ha hne
      have hjM : j ∈ M := Classical.byContradiction fun h => hp.ne' (hs j h)
      have hlt : lotteryVirtualValue L H f v a t < F b t := by
        calc
          _ < ∑ k, a k * F b t := Finset.sum_lt_sum
            (fun k _ => mul_le_mul_of_nonneg_left (htop k) (ha.1 k))
            ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hwin j hjM hj) hp⟩
          _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]
      have hle := hd t ht
      rw [pmV] at hle
      exact not_lt.mpr (hi.trans hle) hlt
    subst a
    simpa only [pmV] using hd
  rintro ⟨a, ha, hne, hd⟩
  simp only [pmV] at hd
  have hem (j : Bundle n) (hp : 0 < a j) : ∀ s ∈ typeSpace L H, F j s ≤ F b s := by
    apply tie j
    by_contra! hn
    apply not_lt.mpr (hd t ht)
    calc
      _ < ∑ k, a k * F b t := Finset.sum_lt_sum
        (fun k _ => mul_le_mul_of_nonneg_left (htop k) (ha.1 k))
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left hn hp⟩
      _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]
  obtain ⟨j, hj, hp⟩ := offMass ha hne
  obtain ⟨s, hs, hne'⟩ := hS.2.2.1 j b hj
  apply not_lt.mpr (hd s hs)
  calc
    _ < ∑ k, a k * F b s := by
      apply Finset.sum_lt_sum
      · intro k _
        rcases (ha.1 k).eq_or_lt with he | hk
        · rw [← he, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left (hem k hk s hs) hk.le
      exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hem j hp s hs) hne') hp⟩
    _ = _ := by rw [← Finset.sum_mul, ha.2, one_mul]

private lemma univUE (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) :
    IsOptimalMenuUE L H f v Finset.univ := by
  intro t _
  obtain ⟨b, hb, hs⟩ := Finset.univ.exists_max_image
    (fun i => virtualValue L H f v i t) Finset.univ_nonempty
  exact ⟨b, hb, fun i => hs i (Finset.mem_univ _)⟩

private lemma existsUE (L H : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) :
    ∃ M, IsMinimalOptimalMenuUE L H f v M := by
  classical
  let S := Finset.univ.filter fun M => IsOptimalMenuUE L H f v M
  have hne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, univUE L H f v⟩⟩
  obtain ⟨M, hm, hmin⟩ := S.exists_min_image Finset.card hne
  exact ⟨M, (Finset.mem_filter.mp hm).2, fun N hN hn =>
    not_lt.mpr (hmin N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)) (Finset.card_lt_card hN)⟩

private lemma strictIn {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M)
    {b : Bundle n} (h : StrictBestResponse L H f v b) : b ∈ M := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨c, hc, htop⟩ := hm t ht
  by_cases he' : c = b
  · rwa [← he']
  exact (not_lt.mpr (htop b) (he c he')).elim

private lemma emptyStrict (hS : Standing L H f v) : StrictBestResponse L H f v ∅ := by
  have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr hS.1.1.le
  refine ⟨L, hl, fun b hb => ?_⟩
  rw [emptyZero hS.2.1 hl]
  exact hS.2.2.2 b hb

private lemma strictMember (hS : Standing L H f v) (hA : Assumption2 L H f v)
    {M : Finset (Bundle n)} (hm : IsMinimalOptimalMenuUE L H f v M)
    {b : Bundle n} (hb : b ∈ M) : StrictBestResponse L H f v b := by
  unfold StrictBestResponse
  by_contra! h
  exact forced hS hA hm hb ((domIff hS b (bundleSC hA b)).mp h)

private lemma minSub (hS : Standing L H f v) (hA : Assumption2 L H f v)
    {M N : Finset (Bundle n)} (hm : IsMinimalOptimalMenuUE L H f v M)
    (hn : IsOptimalMenuUE L H f v N) : M ⊆ N :=
  fun _ hb => strictIn hn (strictMember hS hA hm hb)

private lemma outside (hS : Standing L H f v) (hA : Assumption2 L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M)
    {b : Bundle n} (hb : b ∉ M) : VeryWeaklyDominatedBy L H f v M (pointMass b) := by
  apply coverMix hS M b (bundleSC hA b)
  intro t ht
  obtain ⟨i, hi, hmax⟩ := hm t ht
  exact ⟨i, hi, fun he => hb (he ▸ hi), hmax b⟩

private lemma signSale (hS : Standing L H f v) (hA : Assumption1 L H f v)
    {b : Bundle n} (hb : b ≠ ∅) {u : ℝ} (hu : u ∈ typeSpace L H)
    (he : virtualValue L H f v b u = 0)
    (huq : ∀ t ∈ typeSpace L H, virtualValue L H f v b t = 0 → t = u)
    {t : ℝ} (ht : t ∈ typeSpace L H) :
    (0 ≤ virtualValue L H f v b t ↔ u ≤ t) ∧ (0 < virtualValue L H f v b t ↔ u < t) := by
  let F := virtualValue L H f v b
  have hm : MonotoneOn (fun t => Real.sign (F t)) (typeSpace L H) := by
    have hsc := (hA b ∅).1
    have hs (x : ℝ) (hx : x ∈ typeSpace L H) : F x - virtualValue L H f v ∅ x = F x := by
      rw [emptyZero hS.2.1 hx, sub_zero]
    rcases hsc with h | h
    · intro x hx y hy hxy
      have hh := h hx hy hxy
      change Real.sign (F x - virtualValue L H f v ∅ x) ≤ Real.sign (F y - virtualValue L H f v ∅ y) at hh
      rwa [hs x hx, hs y hy] at hh
    · have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr hS.1.1.le
      have hh := h hl hu hu.1
      dsimp only at hh
      rw [emptyZero hS.2.1 hl, emptyZero hS.2.1 hu, sub_zero, sub_zero, he,
        Real.sign_zero, Real.sign_of_neg (hS.2.2.2 b hb)] at hh
      norm_num at hh
  have hle : 0 ≤ F t ↔ u ≤ t := by
    constructor
    · intro h
      by_contra! hn
      have hlt := lt_of_le_of_ne h (fun hz => hn.ne (huq t ht hz.symm))
      have hs := hm ht hu hn.le
      change Real.sign (F t) ≤ Real.sign (F u) at hs
      rw [show F u = 0 from he, Real.sign_zero, Real.sign_of_pos hlt] at hs
      norm_num at hs
    · intro h
      by_contra! hn
      have hs := hm hu ht h
      change Real.sign (F u) ≤ Real.sign (F t) at hs
      rw [show F u = 0 from he, Real.sign_zero, Real.sign_of_neg hn] at hs
      norm_num at hs
  refine ⟨hle, fun h => lt_of_le_of_ne (hle.mp h.le) ?_, fun h => lt_of_le_of_ne (hle.mpr h.le) ?_⟩
  · intro he'
    exact h.ne' (he' ▸ he)
  · exact fun hz => h.ne' (huq t ht hz.symm)

private lemma saleWins (hS : Standing L H f v) (hA : Assumption1 L H f v)
    {Q : Bundle n → ℝ} (hQ : IsSoldAloneQuantity L H f v Q)
    {b c : Bundle n} (hb : b ≠ ∅) (hc : c ≠ ∅) (hq : Q b ≤ Q c) (hv : v b H ≤ v c H)
    {t : ℝ} (ht : t ∈ typeSpace L H) (h : 0 ≤ virtualValue L H f v b t) :
    virtualValue L H f v b t ≤ virtualValue L H f v c t := by
  obtain ⟨u, hu, eu, uq, qu⟩ := hQ b hb
  obtain ⟨w, hw, ew, wq, qw⟩ := hQ c hc
  have hwu : w ≤ u := by
    by_contra! hn
    linarith [cdfStrict hS.1 hu hw hn]
  have htu := (signSale hS hA hb hu eu uq ht).1.mp h
  have hc' := (signSale hS hA hc hw ew wq hu).1.mpr hwu
  have hs := (hA b c).1
  apply signLe.mp
  rcases hs with hs | hs
  · have htop : virtualValue L H f v b H ≤ virtualValue L H f v c H := by
      rwa [vvTop hS, vvTop hS]
    exact (hs ht (Set.right_mem_Icc.mpr hS.1.1.le) ht.2).trans (signLe.mpr htop)
  · exact (hs hu ht htu).trans (signLe.mpr (eu.le.trans hc'))

private lemma rootStrict (hS : Standing L H f v) (hA : Assumption1 L H f v)
    {Q : Bundle n → ℝ} (hQ : IsSoldAloneQuantity L H f v Q)
    {r : Bundle n} (hr : r ≠ ∅) (hu : ∀ b : Bundle n, b ≠ ∅ → b ≠ r → Q b < Q r)
    (hp : 0 < v r H) : StrictBestResponse L H f v r := by
  classical
  obtain ⟨u, htu, eu, uq, qu⟩ := hQ r hr
  have htop : u < H := (signSale hS hA hr htu eu uq (Set.right_mem_Icc.mpr hS.1.1.le)).2.mp
    (by rwa [vvTop hS])
  let R := Finset.univ.filter fun b : Bundle n => b ≠ ∅ ∧ b ≠ r
  let C := fun b => {t | t ∈ typeSpace L H ∧ 0 ≤ virtualValue L H f v b t}
  have hcl : IsClosed (⋃ b ∈ R, C b) := isClosed_biUnion_finset fun b _ =>
    isClosed_Icc.isClosed_le continuousOn_const (contV hS b)
  have hnot : u ∈ (⋃ b ∈ R, C b)ᶜ := by
    intro h
    obtain ⟨b, hb, _, he⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨_, hne, hbr⟩ := Finset.mem_filter.mp hb
    obtain ⟨w, hw, ew, wq, qw⟩ := hQ b hne
    have hwu := (signSale hS hA hne hw ew wq htu).1.mp he
    have hle := (cdfStrict hS.1).monotoneOn hw htu hwu
    linarith [hu b hne hbr]
  have hmem : (⋃ b ∈ R, C b)ᶜ ∩ Set.Iio H ∈ 𝓝 u :=
    inter_mem (hcl.isOpen_compl.mem_nhds hnot) (Iio_mem_nhds htop)
  have hright : (⋃ b ∈ R, C b)ᶜ ∩ Set.Iio H ∈ 𝓝[>] u := mem_nhdsWithin_of_mem_nhds hmem
  obtain ⟨t, ⟨htc, hth⟩, hut⟩ := Filter.nonempty_of_mem
    (inter_mem hright self_mem_nhdsWithin)
  have ht : t ∈ typeSpace L H := ⟨htu.1.trans (le_of_lt hut), le_of_lt hth⟩
  have hpos := (signSale hS hA hr htu eu uq ht).2.mpr hut
  refine ⟨t, ht, fun b hbr => ?_⟩
  by_cases hne : b = ∅
  · rwa [hne, emptyZero hS.2.1 ht]
  have hneg : virtualValue L H f v b t < 0 := by
    by_contra! hn
    exact htc (Set.mem_iUnion₂.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hbr⟩, ht, hn⟩)
  exact hneg.trans hpos

private lemma saleDet (hS : Standing L H f v) (hA : Assumption1 L H f v)
    (hB : Assumption2 L H f v) {Q : Bundle n → ℝ} (hQ : IsSoldAloneQuantity L H f v Q)
    {r b : Bundle n} (hr : r ≠ ∅) (hb : b ≠ ∅) (hq : Q b < Q r)
    (hpr : 0 < virtualValue L H f v r H) (hpb : 0 < virtualValue L H f v b H) :
    virtualValue L H f v r H * virtualValue L H f v b L <
      virtualValue L H f v b H * virtualValue L H f v r L := by
  let F := virtualValue L H f v
  obtain ⟨u, hu, eu, uq, qu⟩ := hQ r hr
  obtain ⟨w, hw, ew, wq, qw⟩ := hQ b hb
  have hneg : F b u < 0 := by
    by_contra! hn
    have hwu := (signSale hS hA hb hw ew wq hu).1.mp hn
    linarith [(cdfStrict hS.1).monotoneOn hw hu hwu]
  let p := F r H / (F r H + F b H)
  let q := F b H / (F r H + F b H)
  have hd : 0 < F r H + F b H := add_pos hpr hpb
  have hp : 0 < p := div_pos hpr hd
  have hq' : 0 < q := div_pos hpb hd
  have he : p + q = 1 := by unfold p q; rw [← add_div, div_self hd.ne']
  have hs := hB _ (convex_stdSimplex ℝ _ (pm ∅) (pm r) hp.le hq'.le he)
    _ (convex_stdSimplex ℝ _ (pm b) (pm ∅) hp.le hq'.le he)
  simp only [mixV, pmV] at hs
  by_contra! hn
  have hl : L ∈ typeSpace L H := Set.left_mem_Icc.mpr hS.1.1.le
  have hh : H ∈ typeSpace L H := Set.right_mem_Icc.mpr hS.1.1.le
  have hlow : q * F r L ≤ p * F b L := by
    unfold p q
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hn hd.le
  have htop : q * F r H = p * F b H := by unfold p q; ring
  have hc := ends hs (by simp only [emptyZero hS.2.1 hl, mul_zero, zero_add, add_zero]; exact hlow)
    (by simp only [emptyZero hS.2.1 hh, mul_zero, zero_add, add_zero]; exact htop.le) hu
  simp only [emptyZero hS.2.1 hu, eu, mul_zero, zero_add, add_zero] at hc
  exact not_lt.mpr hc (mul_neg_of_pos_of_neg hp hneg)

private lemma supportEdge (hS : Standing L H f v) (hA : Assumption2 L H f v)
    {M : Finset (Bundle n)} (hm : IsOptimalMenuUE L H f v M)
    {b c : Bundle n} (hf : virtualValue L H f v c L < virtualValue L H f v b L ∨
      virtualValue L H f v c H < virtualValue L H f v b H)
    {α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (he : α * virtualValue L H f v c L + β * virtualValue L H f v c H =
      α * virtualValue L H f v b L + β * virtualValue L H f v b H)
    (h : ∀ j ∈ M, j ≠ b → j ≠ c →
      α * virtualValue L H f v j L + β * virtualValue L H f v j H <
      α * virtualValue L H f v b L + β * virtualValue L H f v b H) : b ∈ M := by
  by_contra hn
  obtain ⟨a, ha', hs, _, hd⟩ := outside hS hA hm hn
  simp only [pmV] at hd
  have hl := hd L (Set.left_mem_Icc.mpr hS.1.1.le)
  have hh := hd H (Set.right_mem_Icc.mpr hS.1.1.le)
  have hne : a ≠ pointMass c := by
    intro e
    rw [e, pmV] at hl hh
    exact hf.elim (not_lt.mpr hl) (not_lt.mpr hh)
  let P := fun j => α * virtualValue L H f v j L + β * virtualValue L H f v j H
  have hle : P b ≤ ∑ j, a j * P j := by
    calc
      _ ≤ α * lotteryVirtualValue L H f v a L + β * lotteryVirtualValue L H f v a H :=
        add_le_add (mul_le_mul_of_nonneg_left hl ha.le) (mul_le_mul_of_nonneg_left hh hb.le)
      _ = _ := by
        unfold lotteryVirtualValue P
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨i, hi, hp⟩ := offMass ha' hne
  have hiM : i ∈ M := Classical.byContradiction fun e => hp.ne' (hs _ e)
  apply not_lt.mpr hle
  calc
    _ < ∑ j, a j * P b := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j ∈ M
        · apply mul_le_mul_of_nonneg_left _ (ha'.1 j)
          by_cases e : j = c
          · subst j; exact he.le
          exact (h j hj (fun e' => hn (e' ▸ hj)) e).le
        rw [hs j hj, zero_mul, zero_mul]
      exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i hiM (fun e => hn (e ▸ hiM)) hi) hp⟩
    _ = _ := by rw [← Finset.sum_mul, ha'.2, one_mul]

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA1 : Assumption1 tlo thi f v) (hA2 : Assumption2 tlo thi f v)
    (Q : Bundle n → ℝ) (hQ : IsSoldAloneQuantity tlo thi f v Q) (broot : Bundle n) (hroot : RootConditions thi v Q broot)
    (hv : ∀ b1 b2 : Bundle n, broot ⊆ b1 → b1 ⊂ b2 → v b1 thi < v b2 thi)
    (i : Fin n) (hi : IsLeastFavoriteGood thi v broot i)
    (hbranch : BranchingCondition (fun b => virtualValue tlo thi f v b thi)
      (fun b => virtualValue tlo thi f v b tlo) broot i) :
    (∃ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M) ∧
      ∀ M : Finset (Bundle n), IsMinimalOptimalMenuMP tlo thi f v M →
        IsTreeMenu M ∧ broot ∈ M ∧ insert i broot ∈ M ∧ Finset.univ \ {i} ∈ M ∧
          Finset.univ ∈ M := by
  classical
  let R := broot
  let U : Bundle n := Finset.univ
  let A := insert i R
  let D := U \ {i}
  let lo := fun b => virtualValue tlo thi f v b tlo
  let high := fun b => virtualValue tlo thi f v b thi
  change BranchingCondition high lo R i at hbranch
  obtain ⟨l₁, l₂, m₁, m₂, ha, hd, ea, ed, hm₁, hm₂, hl₁, hl₂, hl, hk, hk', hrest⟩ := hbranch
  change high A = _ at ha
  change high D = _ at hd
  change lo A = _ at ea
  change lo D = _ at ed
  have hnr : R ≠ ∅ := hroot.1.1
  have har : A ≠ R := hi.2.1
  have hra : R ⊆ A := Finset.subset_insert _ _
  have hru : R ⊂ U := ⟨Finset.subset_univ _, fun h => har
    (Finset.Subset.antisymm ((Finset.subset_univ A).trans h) hra)⟩
  have hna : A ≠ ∅ := fun e => hnr (Finset.Subset.antisymm (hra.trans (by rw [e])) (Finset.empty_subset _))
  have hnu : U ≠ ∅ := fun e => hnr (Finset.Subset.antisymm (hru.1.trans (by rw [e])) (Finset.empty_subset _))
  have hp := hroot.2 ∅ (fun h => hnr (Finset.Subset.antisymm h (Finset.empty_subset _)))
  rw [hS.2.1.1 thi (Set.right_mem_Icc.mpr hS.1.1.le)] at hp
  have hrp : 0 < high R := by unfold high; rw [vvTop hS]; exact hp
  have hhigh : high R < high U := by
    unfold high
    rw [vvTop hS, vvTop hS]
    exact hv R U (Finset.Subset.refl _) hru
  have ha' : high R < high A := by linarith only [ha, mul_pos hl₁.1 (sub_pos.mpr hhigh)]
  have hdet : high R * lo A < high A * lo R :=
    saleDet hS hA1 hA2 hQ hnr hna (hroot.1.2 A hna har) hrp (hrp.trans ha')
  have hlr : lo R < 0 := hS.2.2.2 R hnr
  have hloA : lo A < lo R := by
    apply lt_of_mul_lt_mul_left _ hrp.le
    exact hdet.trans (mul_lt_mul_of_neg_right ha' hlr)
  have hlo : lo U < lo R := by
    by_contra! hn
    have h := mul_nonneg hm₁.1.le (sub_nonneg.mpr hn)
    linarith only [h, ea, hloA]
  have hD : lo U < lo D := by linarith only [ed, mul_pos (sub_pos.mpr hm₂.2) (sub_pos.mpr hlo)]
  have hAD : high A < high D := by
    linarith only [ha, hd, mul_pos (sub_pos.mpr hl) (sub_pos.mpr hhigh)]
  have hand : ¬ A ⊆ D := by
    intro h
    have hiD : i ∈ D := h (Finset.mem_insert_self _ _)
    exact (Finset.mem_sdiff.mp hiD).2 (Finset.mem_singleton_self _)
  have hdna : ¬ D ⊆ A := by
    intro hda
    have he : D ≠ A := fun e => hAD.ne (congrArg high e.symm)
    have hrd : R ⊆ D := by
      intro j hj
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro e
      have hij := Finset.mem_singleton.mp e
      exact har (Finset.insert_eq_of_mem (hij ▸ hj))
    unfold high at hAD
    rw [vvTop hS, vvTop hS] at hAD
    exact lt_asymm hAD (hv D A hrd (Finset.ssubset_iff_subset_ne.mpr ⟨hda, he⟩))
  have hr : Regular tlo thi f v := fun b c _ _ => hA1 b c
  obtain ⟨M, hM⟩ := existsUE tlo thi f v
  refine ⟨⟨M, (minimalIff hS hr _).mpr hM⟩, ?_⟩
  intro N hN
  have hn := (minimalIff hS hr _).mp hN
  have hrN : R ∈ N := strictIn hn.1 (rootStrict hS hA1 hQ hnr hroot.1.2 hp)
  have hsub : ∀ b ∈ N, b ≠ ∅ → R ⊆ b := by
    intro b hb he
    by_contra hnot
    obtain ⟨t, ht, hstrict⟩ := strictMember hS hA2 hn hb
    have h0 := hstrict ∅ he.symm
    rw [emptyZero hS.2.1 ht] at h0
    have hbr : b ≠ R := fun e => hnot (e.symm ▸ Finset.Subset.refl _)
    have hle := saleWins hS hA1 hQ he hnr (hroot.1.2 b he hbr).le (hroot.2 b hnot).le ht h0.le
    exact not_lt.mpr hle (hstrict R hbr.symm)
  have huN : U ∈ N := by
    apply strictIn hn.1
    refine ⟨thi, Set.right_mem_Icc.mpr hS.1.1.le, fun b hb => ?_⟩
    rw [vvTop hS, vvTop hS]
    by_cases hs : R ⊆ b
    · exact hv b U hs (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hb⟩)
    exact (hroot.2 b hs).trans (hv R U (Finset.Subset.refl _) hru)
  let X := high U - high R
  let Y := lo R - lo U
  let k₁ := m₁ / l₁
  let k₂ := (1 - m₂) / (1 - l₂)
  have hX : 0 < X := sub_pos.mpr hhigh
  have hY : 0 < Y := sub_pos.mpr hlo
  have hXY := mul_pos hX hY
  have hk₁ : 0 < k₁ := div_pos hm₁.1 hl₁.1
  have hkk : k₁ < k₂ := hk.trans hk'
  have hk₂ := hk₁.trans hkk
  have e₁ : k₁ * l₁ = m₁ := div_mul_cancel₀ _ hl₁.1.ne'
  have e₂ : k₂ * (1 - l₂) = 1 - m₂ := div_mul_cancel₀ _ (sub_pos.mpr hl₂.2).ne'
  have h₁ : k₁ * (l₂ - l₁) < m₂ - m₁ := (lt_div_iff₀ (sub_pos.mpr hl)).mp hk
  have h₂ : m₂ - m₁ < k₂ * (l₂ - l₁) := (div_lt_iff₀ (sub_pos.mpr hl)).mp hk'
  have k₁lt : k₁ < 1 := by
    linarith only [h₁, e₁, e₂, mul_lt_mul_of_pos_right hkk (sub_pos.mpr hl₂.2)]
  have k₂gt : 1 < k₂ := by
    linarith only [h₂, e₁, e₂, mul_lt_mul_of_pos_right hkk hl₁.1]
  let P := fun (k : ℝ) b => X * lo b + k * Y * high b
  have eq (k : ℝ) (b : Bundle n) (l m : ℝ)
      (eh : high b = l * high U + (1 - l) * high R)
      (el : lo b = m * lo U + (1 - m) * lo R) :
      P k b - P k R = (k * l - m) * (X * Y) := by
    unfold P X Y
    rw [eh, el]; ring
  have eqU (k : ℝ) : P k U - P k R = (k - 1) * (X * Y) := by unfold P X Y; ring
  have eqA (k : ℝ) := eq k A l₁ m₁ ha ea
  have eqD (k : ℝ) := eq k D l₂ m₂ hd ed
  have ea₁ : P k₁ R = P k₁ A := by
    have e := eqA k₁
    rw [e₁, sub_self, zero_mul] at e
    exact (sub_eq_zero.mp e).symm
  have ed₂ : P k₂ U = P k₂ D := by
    have e := eqD k₂
    rw [show k₂ * l₂ - m₂ = k₂ - 1 by linarith only [e₂]] at e
    linarith only [e, eqU k₂]
  have posR : 0 < P k₁ R := by
    have h : l₁ * P k₁ R = high A * lo R - high R * lo A := by
      unfold P X Y
      rw [ha, ea]
      linear_combination (lo R - lo U) * high R * e₁
    exact pos_of_mul_pos_right (h.symm ▸ sub_pos.mpr hdet) hl₁.1.le
  have posR' : 0 < P k₂ R := by
    apply posR.trans
    unfold P
    exact add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hkk hY) hrp) _
  have hd₁ : P k₁ D < P k₁ A := by
    have h : k₁ * l₂ - m₂ < 0 := by linarith only [e₁, h₁]
    linarith only [eqD k₁, ea₁, mul_neg_of_neg_of_pos h hXY]
  have hu₁ : P k₁ U < P k₁ A := by
    linarith only [eqU k₁, ea₁, mul_neg_of_neg_of_pos (sub_neg.mpr k₁lt) hXY]
  have ha₂ : P k₂ A < P k₂ D := by
    have h : k₂ * l₁ - m₁ < k₂ * l₂ - m₂ := by linarith only [h₂]
    linarith only [eqD k₂, eqA k₂, mul_lt_mul_of_pos_right h hXY]
  have hr₂ : P k₂ R < P k₂ D := by
    linarith only [eqU k₂, ed₂, mul_pos (sub_pos.mpr k₂gt) hXY]
  have pzero (k : ℝ) : P k ∅ = 0 := by
    unfold P high lo
    rw [emptyZero hS.2.1 (Set.left_mem_Icc.mpr hS.1.1.le),
      emptyZero hS.2.1 (Set.right_mem_Icc.mpr hS.1.1.le)]
    ring
  have others (b : Bundle n) (hb : b ∈ N) (hrb : b ≠ R) (hub : b ≠ U) (hab : b ≠ A) (hdb : b ≠ D) :
      P k₁ b < P k₁ A ∧ P k₂ b < P k₂ D := by
    by_cases hne : b = ∅
    · rw [hne, pzero, pzero, ← ea₁]
      exact ⟨posR, posR'.trans hr₂⟩
    obtain ⟨l, m, eh, el, e1, e2, _⟩ := hrest b (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub b hb hne, hrb.symm⟩) (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hub⟩) hab hdb
    have g1 : k₁ * l - m < 0 := sub_neg.mpr e1
    have hdiv : (m₂ - l₂) / (1 - l₂) = 1 - k₂ := by
      apply (div_eq_iff (sub_pos.mpr hl₂.2).ne').mpr
      linarith only [e₂]
    rw [hdiv] at e2
    have g2 : k₂ * l - m < k₂ - 1 := by change k₂ * l + (1 - k₂) < m at e2; linarith only [e2]
    constructor
    · linarith only [eq k₁ b l m eh el, ea₁, mul_neg_of_neg_of_pos g1 hXY]
    · linarith only [eq k₂ b l m eh el, ed₂, eqU k₂, mul_lt_mul_of_pos_right g2 hXY]
  have haN : A ∈ N := by
    apply supportEdge hS hA2 hn.1 (Or.inr ha') hX (mul_pos hk₁ hY) ea₁
    intro b hb hba hbr
    by_cases hbu : b = U
    · subst b; exact hu₁
    by_cases hbd : b = D
    · subst b; exact hd₁
    exact (others b hb hbr hbu hba hbd).1
  have hdN : D ∈ N := by
    apply supportEdge hS hA2 hn.1 (Or.inl hD) hX (mul_pos hk₂ hY) ed₂
    intro b hb hbd hbu
    by_cases hbr : b = R
    · subst b; exact hr₂
    by_cases hba : b = A
    · subst b; exact ha₂
    exact (others b hb hbr hbu hba hbd).2
  exact ⟨⟨⟨R, hrN, hnr, hsub⟩, A, haN, D, hdN, hand, hdna⟩, hrN, haN, hdN, huN⟩
