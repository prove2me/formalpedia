-- Prove2me | solution 1 for WastefulSignaling.equation_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:55:14.405474+00:00
-- url     : https://prove2.me/submissions/911f2d1a-fa05-4c08-aced-c8bff69773e2

import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open WastefulSignaling Set Filter Topology MeasureTheory
open scoped ENNReal
namespace WasteProof
variable {b : ℝ≥0∞} {s : ℝ} {B D A : ℝ → ℝ} {S : ℝ → ℝ≥0∞}

private lemma posmem {T x : ℝ} (ht : T ∈ posTypes b) (hx : x ∈ Ioc 0 T) :
    x ∈ posTypes b := ⟨hx.1,(ENNReal.ofReal_le_ofReal hx.2).trans ht.2⟩

private lemma intmem {T x : ℝ} (ht : T ∈ posTypes b) (hx : x ∈ Ioo 0 T) :
    x ∈ interiorTypes b := ⟨hx.1,(ENNReal.ofReal_lt_ofReal_iff ht.1).2 hx.2 |>.trans_le ht.2⟩

private lemma typemem {T x : ℝ} (ht : T ∈ posTypes b) (hx : x ∈ Icc 0 T) :
    x ∈ typeSpace b := ⟨hx.1,(ENNReal.ofReal_le_ofReal hx.2).trans ht.2⟩

private lemma benefit_reg (e : IsMultiplicativeEnv b s B D S) {T : ℝ} (ht : T ∈ posTypes b) :
    ContinuousOn B (Icc 0 T) ∧ B 0 = 0 ∧ ∀ x ∈ Ioo 0 T, 0 < deriv B x := by
  have he := e.2.2.2.2.1
  have hs := e.1.ne'
  have eq : (fun x => s⁻¹ * (s * B x)) = B := by ext; field_simp
  refine ⟨eq ▸ ContinuousOn.const_mul (he.2.1.mono (fun _ h => typemem ht h)) _, ?_, ?_⟩
  · exact (mul_eq_zero.mp he.2.2.1).resolve_left hs
  intro x hx
  have hd := he.2.2.2.2 x (intmem ht hx)
  rw [deriv_const_mul_field] at hd
  exact pos_of_mul_pos_right hd e.1.le

private noncomputable def R (S : ℝ → ℝ≥0∞) (x : ℝ) := (S x).toReal
private noncomputable def K (D : ℝ → ℝ) := deriv (fun a => (ENNReal.ofReal (D a)).toReal) 1

private lemma marg (x : ℝ) :
    costDerivA (mulCost D S) 1 x = K D * R S x := by
  simp [costDerivA,mulCost,ENNReal.toReal_mul,deriv_mul_const_field,K,R]

private lemma strain_reg (e : IsMultiplicativeEnv b s B D S) {T : ℝ} (ht : T ∈ posTypes b) :
    (∀ x ∈ Ioc 0 T, 0 < R S x) ∧ ContinuousOn (R S) (Ioc 0 T) ∧
    ∀ x ∈ Ioo 0 T, deriv (R S) x < 0 := by
  have hc := e.2.2.2.2.2
  have hp (x) (hx : x ∈ posTypes b) := (hc.2.2.2.1 1 one_pos x hx).2
  have hk : 0 < K D := pos_of_mul_pos_left ((marg T) ▸ hp T ht) ENNReal.toReal_nonneg
  have eq : (fun x => (K D)⁻¹ * costDerivA (mulCost D S) 1 x) = R S := by
    ext x; rw [marg]; field_simp
  refine ⟨fun x hx => pos_of_mul_pos_right ((marg x) ▸ hp x (posmem ht hx)) hk.le, ?_, ?_⟩
  · rw [← eq]
    apply ContinuousOn.const_mul
    exact hc.2.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨show (0:ℝ) < 1 from one_pos,posmem ht hx⟩)
  intro x hx
  have h := hc.2.2.2.2.2.1 1 one_pos x (posmem ht ⟨hx.1,hx.2.le⟩)
  have hn : posTypes b ∈ 𝓝 x := mem_of_superset (Ioo_mem_nhds hx.1 hx.2)
    (fun y hy => posmem ht ⟨hy.1,hy.2.le⟩)
  rw [derivWithin_of_mem_nhds hn] at h
  simp_rw [marg] at h
  rw [deriv_const_mul_field] at h
  exact neg_of_mul_neg_right h hk.le

private noncomputable def F (s : ℝ) (D A : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else D (A x) / s

private lemma incentive (e : IsMultiplicativeEnv b s B D S)
    (a : IsSeparatingEqPure b (fun t => s * B t) (mulCost D S) A) {T : ℝ} (ht : T ∈ posTypes b) :
    (∀ x ∈ Ioc 0 T, 0 ≤ F s D A x ∧ F s D A x ≤ B x / R S x) ∧
    (∀ x ∈ Ioc 0 T, ∀ y ∈ Ioc 0 T, (B y - B x) / R S x ≤ F s D A y - F s D A x) := by
  obtain ⟨hact, _, bel, _, hb, hsep, hic⟩ := a
  have act (x) (hx : x ∈ typeSpace b) : 0 ≤ A x := by
    by_contra! hn
    simpa [Measure.dirac_apply_of_mem (show A x ∈ Iio 0 from hn)] using (hact x hx).2
  have hc := e.2.2.2.2.2
  have hn := e.2.2.2.2.1.1
  have ri (x) (hx : x ∈ Ioc 0 T) (v : ℝ) (hv : 0 ≤ v) :
      s * B (bel v) + D (A x) * R S x ≤ s * B x + D v * R S x := by
    have tx := typemem ht ⟨hx.1.le,hx.2⟩
    have px := posmem ht hx
    have i := hic x tx
    rw [ae_dirac_eq, eventually_pure] at i
    have H := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hc.1 v hv x px⟩) (i v hv)
    dsimp only at H
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ (act x tx) x px),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ hv x px)] at H
    simpa only [ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ (act x tx) x px),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (hc.1 _ hv x px), mulCost, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (e.2.1 _ (act x tx)), ENNReal.toReal_ofReal (e.2.1 _ hv),
      ENNReal.toReal_ofReal (hn _ tx), ENNReal.toReal_ofReal (hn _ (hb _ hv)), R] using H
  have hr := (strain_reg e ht).1
  constructor
  · intro x hx
    have dn := e.2.1 _ (act x (typemem ht ⟨hx.1.le,hx.2⟩))
    have h0 : D 0 = 0 := by
      have hz := hc.2.2.1 x (posmem ht hx)
      rcases mul_eq_zero.mp hz with h|h
      · exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (e.2.1 _ le_rfl)
      · exact False.elim (e.2.2.1 _ (typemem ht ⟨hx.1.le,hx.2⟩) h)
    have h := ri x hx 0 le_rfl
    rw [h0, zero_mul, add_zero] at h
    have hn0 := hn _ (hb 0 le_rfl)
    simp only [F, if_neg hx.1.ne']
    refine ⟨div_nonneg dn e.1.le, ?_⟩
    rw [div_le_div_iff₀ e.1 (hr x hx)]
    linarith
  · intro x hx y hy
    have ty := typemem ht ⟨hy.1.le,hy.2⟩
    have i := ri x hx (A y) (act y ty)
    have h := hsep y ty
    rw [ae_dirac_eq, eventually_pure] at h
    rw [h] at i
    simp only [F,if_neg hx.1.ne',if_neg hy.1.ne', ← sub_div]
    rw [div_le_div_iff₀ (hr x hx) e.1]
    linarith

private lemma primitive (e : IsMultiplicativeEnv b s B D S)
    (a : IsSeparatingEqPure b (fun t => s * B t) (mulCost D S) A) {T : ℝ} (ht : T ∈ posTypes b) :
    ContinuousOn (F s D A) (Icc 0 T) ∧
    ∀ x ∈ Ioo 0 T, HasDerivAt (F s D A) (deriv B x / R S x) x := by
  obtain ⟨bound, ic⟩ := incentive e a ht
  obtain ⟨rp,rc,rd⟩ := strain_reg e ht
  obtain ⟨bc,bz,bd⟩ := benefit_reg e ht
  have anti : AntitoneOn (R S) (Ioc 0 T) :=
    (strictAntiOn_of_deriv_neg (convex_Ioc ..) rc (by rwa [interior_Ioc])).antitoneOn
  have hT : T ∈ Ioc 0 T := ⟨ht.1,le_rfl⟩
  have bounds (x y) (hx : x ∈ Ioc 0 T) (hy : y ∈ Ioc 0 T) :
      (B y - B x) / R S x ≤ F s D A y - F s D A x ∧
      F s D A y - F s D A x ≤ (B y - B x) / R S y := by
    refine ⟨ic x hx y hy, ?_⟩
    have h := ic y hy x hx
    rw [← neg_sub (B y), neg_div] at h
    linarith
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with hz|hp
    · subst x
      have hu : ∀ x ∈ Icc 0 T, F s D A x ≤ B x / R S T := by
        intro x hx
        rcases hx.1.eq_or_lt with hz|hp
        · subst x; simp [F,bz]
        have px : x ∈ Ioc 0 T := ⟨hp,hx.2⟩
        have h := bound x px
        exact h.2.trans (div_le_div_of_nonneg_left
          (nonneg_of_mul_nonneg_right (e.2.2.2.2.1.1 _ (typemem ht hx)) e.1) (rp _ hT) (anti px hT hx.2))
      have hl : ∀ x ∈ Icc 0 T, 0 ≤ F s D A x := by
        intro x hx
        rcases hx.1.eq_or_lt with hz|hp
        · subst x; simp [F]
        exact (bound _ ⟨hp,hx.2⟩).1
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := F s D A)
        (g := fun _ => 0) (h := fun x => B x / R S T)
      · simpa [F] using (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[Icc 0 T] 0))
      · simpa [bz,F] using (bc 0 hx).tendsto.div_const (R S T)
      · exact Filter.mem_of_superset self_mem_nhdsWithin hl
      · exact Filter.mem_of_superset self_mem_nhdsWithin hu
    · have px : x ∈ Ioc 0 T := ⟨hp,hx.2⟩
      have ev : ∀ᶠ y in 𝓝[Icc 0 T] x, y ∈ Ioc 0 T := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp)] with y hy hy' using ⟨hy',hy.2⟩
      have rlim := (rc x px).tendsto.mono_left (show 𝓝[Icc 0 T] x ≤ 𝓝[Ioc 0 T] x from le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ev))
      have blim := (bc x hx).tendsto.sub_const (B x)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := F s D A)
        (g := fun y => (B y - B x) / R S x + F s D A x)
        (h := fun y => (B y - B x) / R S y + F s D A x)
      · simpa using (blim.div_const (R S x)).add_const (F s D A x)
      · simpa using (blim.div rlim (rp _ px).ne').add_const (F s D A x)
      · filter_upwards [ev] with y hy using by linarith [(bounds x y px hy).1]
      · filter_upwards [ev] with y hy using by linarith [(bounds x y px hy).2]
  · intro x hx
    have px : x ∈ Ioc 0 T := ⟨hx.1,hx.2.le⟩
    have hn : Ioc 0 T ∈ 𝓝 x := mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Ioc_self
    have rl := (rc x px).continuousAt hn
    have db := (differentiableAt_of_deriv_ne_zero (bd x hx).ne').hasDerivAt.tendsto_slope
    have l := db.div_const (R S x)
    have u := db.div (rl.tendsto.mono_left nhdsWithin_le_nhds) (rp _ px).ne'
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using l.min u) (by simpa using l.max u)
    all_goals
      filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with y hy hn'
      have h := bounds x y px hy
      simp only [slope_def_field]
      have ne : y ≠ x := hn'
      rcases lt_or_gt_of_ne ne with hl|hl
      all_goals
        try simp only [Pi.min_apply, Pi.max_apply, Pi.div_apply, slope_def_field]
        first
        | apply min_le_of_right_le; rw [div_right_comm]; exact (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right h.2 (inv_nonpos.mpr (sub_nonpos.mpr hl.le)))
        | apply min_le_of_left_le; rw [div_right_comm]; exact div_le_div_of_nonneg_right h.1 (sub_nonneg.mpr hl.le)
        | apply le_max_of_le_left; rw [div_right_comm (B y - B x)]; exact (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right h.1 (inv_nonpos.mpr (sub_nonpos.mpr hl.le)))
        | apply le_max_of_le_right; rw [div_right_comm (B y - B x)]; exact div_le_div_of_nonneg_right h.2 (sub_nonneg.mpr hl.le)
end WasteProof

open WasteProof

theorem solution (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞)
    (henv : IsMultiplicativeEnv θbar s B D S) (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure θbar (fun t => s * B t) (mulCost D S) A)
    (θ : ℝ) (hθ : θ ∈ posTypes θbar) :
    (mulCost D S (A θ) θ).toReal = D (A θ) * (S θ).toReal ∧
    (mulCost D S (A θ) θ).toReal =
      s * (S θ).toReal * ∫ t in (0 : ℝ)..θ, deriv B t / (S t).toReal ∧
    waste (fun t => s * B t) (mulCost D S) A θ =
      (S θ).toReal / B θ * ∫ t in (0 : ℝ)..θ, deriv B t / (S t).toReal := by
  obtain ⟨hc,hd⟩ := primitive henv hA hθ
  have ht := hθ.1
  obtain ⟨rp,_,_⟩ := strain_reg henv hθ
  have bd := (benefit_reg henv hθ).2.2
  have hi : IntervalIntegrable (fun x => deriv B x / R S x) volume 0 θ := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := F s D A)
    · simpa [uIcc_of_le ht.le] using hc
    · simpa [min_eq_left ht.le,max_eq_right ht.le] using hd
    · simp only [min_eq_left ht.le,max_eq_right ht.le]
      exact fun x hx => div_nonneg (bd x hx).le (rp x ⟨hx.1,hx.2.le⟩).le
  have ih := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hc hd hi
  simp [F,ht.ne',R] at ih
  have ha : 0 ≤ A θ := by
    by_contra! neg
    simpa [Measure.dirac_apply_of_mem (show A θ ∈ Iio 0 from neg)] using
      (hA.1 θ ⟨ht.le,hθ.2⟩).2
  have cost : (mulCost D S (A θ) θ).toReal = D (A θ) * (S θ).toReal := by
    simp [mulCost,ENNReal.toReal_mul,ENNReal.toReal_ofReal (henv.2.1 _ ha)]
  rw [ih]
  refine ⟨cost, ?_, ?_⟩
  · rw [cost]; field_simp [henv.1.ne'] <;> ring
  · rw [waste,cost]; ring_nf
