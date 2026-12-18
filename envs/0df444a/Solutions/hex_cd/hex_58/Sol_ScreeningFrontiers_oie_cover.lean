-- Prove2me | solution 1 for ScreeningFrontiers.oie_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:52.72973+00:00
-- url     : https://prove2.me/submissions/7f44dbb0-00a4-49a3-8e97-001a913b2d41

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set ScreeningFrontiers

lemma oie_cover_aux_cont {X : Type*} [TopologicalSpace X] {tl th : ℝ} {o : X} {v vt : X → ℝ → ℝ}
    (hM : IsScreeningModel tl th o v vt) {s : ℝ} (hs : s ∈ Icc tl th) :
    Continuous (fun x => v x s) :=
  hM.2.2.2.1.comp_continuous (Continuous.prodMk continuous_id continuous_const)
    (fun _ => ⟨mem_univ _, hs⟩)

lemma oie_cover_aux_int {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → ℝ} (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))

lemma oie_cover_aux_affine {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (μ : Measure X)
    [IsProbabilityMeasure μ] (Y : Set X) (hY : ∀ᵐ x ∂μ, x ∈ Y) (A B : ℝ)
    (h : ∀ y ∈ Y, A + B * f y ≤ g y) : A + B * ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  have h1 : ∫ x, (A + B * f x) ∂μ = A + B * ∫ x, f x ∂μ := by
    rw [integral_add (integrable_const A) ((oie_cover_aux_int hf μ).const_mul B), integral_const,
      integral_const_mul]
    simp
  rw [← h1]
  exact integral_mono_ae ((integrable_const A).add ((oie_cover_aux_int hf μ).const_mul B))
    (oie_cover_aux_int hg μ) (hY.mono fun x hx => h x hx)

lemma oie_cover_aux_aeeq {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → ℝ} (hf : Continuous f) (μ : Measure X) [IsProbabilityMeasure μ]
    (z : ℝ) (hle : ∀ᵐ x ∂μ, f x ≤ z) (hint : ∫ x, f x ∂μ = z) : ∀ᵐ x ∂μ, f x = z := by
  have hi := oie_cover_aux_int hf μ
  have h0 : ∫ x, (z - f x) ∂μ = 0 := by
    rw [integral_sub (integrable_const z) hi, hint]; simp
  have := (integral_eq_zero_iff_of_nonneg_ae (f := fun x => z - f x)
    (hle.mono fun x hx => sub_nonneg.2 hx) ((integrable_const z).sub hi)).1 h0
  filter_upwards [this] with x hx
  have : z - f x = 0 := hx
  linarith

lemma oie_cover_aux_pair {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → ℝ} (hf : Continuous f) (y y' : X) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    ∫ x, f x ∂(pairLottery y y' α) = (1 - α) * f y + α * f y' := by
  unfold pairLottery
  rw [integral_add_measure ((oie_cover_aux_int hf _).smul_measure ENNReal.ofReal_ne_top)
      ((oie_cover_aux_int hf _).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    integral_dirac' _ _ hf.stronglyMeasurable, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal h0, smul_eq_mul, smul_eq_mul]

lemma oie_cover_aux_ratio {X : Type*} [TopologicalSpace X] {tl th : ℝ} {o : X}
    {v vt : X → ℝ → ℝ} (hM : IsScreeningModel tl th o v vt) {x1 x2 x3 : X} {t s : ℝ}
    (ht : t ∈ Ioo tl th) (hs : s ∈ Icc tl th) (hts : t ≤ s)
    (h12 : v x1 t < v x2 t) (h23 : v x2 t < v x3 t)
    (hm12 : MonotoneOn (fun r => v x2 r - v x1 r) (Icc tl th))
    (hm23 : MonotoneOn (fun r => v x3 r - v x2 r) (Icc tl th))
    (hL : ∀ r ∈ Ioo tl th, incLogDeriv v vt x1 x2 r < incLogDeriv v vt x2 x3 r) :
    (v x2 s - v x1 s) * (v x3 t - v x2 t) ≤ (v x3 s - v x2 s) * (v x2 t - v x1 t) := by
  have htI : t ∈ Icc tl th := Ioo_subset_Icc_self ht
  have hsub : Icc t th ⊆ Icc tl th := Icc_subset_Icc ht.1.le le_rfl
  have hpos12 : ∀ r ∈ Icc t th, 0 < v x2 r - v x1 r := fun r hr =>
    lt_of_lt_of_le (sub_pos.2 h12) (hm12 htI (hsub hr) hr.1)
  have hpos23 : ∀ r ∈ Icc t th, 0 < v x3 r - v x2 r := fun r hr =>
    lt_of_lt_of_le (sub_pos.2 h23) (hm23 htI (hsub hr) hr.1)
  have hcont : ∀ x, ContinuousOn (v x) (Icc tl th) := fun x r hr =>
    (hM.2.2.2.2.2.1 x r hr).continuousWithinAt
  have hderiv : ∀ r ∈ Ioo t th, HasDerivAt
      (fun r => Real.log (v x3 r - v x2 r) - Real.log (v x2 r - v x1 r))
      ((vt x3 r - vt x2 r) / (v x3 r - v x2 r) - (vt x2 r - vt x1 r) / (v x2 r - v x1 r)) r := by
    intro r hr
    have hr' : r ∈ Ioo tl th := ⟨lt_of_le_of_lt ht.1.le hr.1, hr.2⟩
    have hd : ∀ x, HasDerivAt (v x) (vt x r) r := fun x =>
      (hM.2.2.2.2.2.1 x r (Ioo_subset_Icc_self hr')).hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    have hr2 : r ∈ Icc t th := Ioo_subset_Icc_self hr
    exact (((hd x3).sub (hd x2)).log (hpos23 r hr2).ne').sub
      (((hd x2).sub (hd x1)).log (hpos12 r hr2).ne')
  have hmono : MonotoneOn (fun r => Real.log (v x3 r - v x2 r) - Real.log (v x2 r - v x1 r))
      (Icc t th) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t th)
    · exact ((((hcont x3).mono hsub).sub ((hcont x2).mono hsub)).log
        (fun r hr => (hpos23 r hr).ne')).sub
        ((((hcont x2).mono hsub).sub ((hcont x1).mono hsub)).log (fun r hr => (hpos12 r hr).ne'))
    · rw [interior_Icc]; intro r hr; exact (hderiv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro r hr
      rw [(hderiv r hr).deriv]
      have hr' : r ∈ Ioo tl th := ⟨lt_of_le_of_lt ht.1.le hr.1, hr.2⟩
      have := hL r hr'
      unfold incLogDeriv at this
      linarith
  have htt : t ∈ Icc t th := ⟨le_rfl, ht.2.le⟩
  have hss : s ∈ Icc t th := ⟨hts, hs.2⟩
  have hFle := hmono htt hss hts
  simp only at hFle
  have a1 := hpos12 t htt
  have a2 := hpos23 t htt
  have a3 := hpos12 s hss
  have a4 := hpos23 s hss
  have hlog : Real.log ((v x3 t - v x2 t) * (v x2 s - v x1 s)) ≤
      Real.log ((v x3 s - v x2 s) * (v x2 t - v x1 t)) := by
    rw [Real.log_mul a2.ne' a3.ne', Real.log_mul a4.ne' a1.ne']; linarith
  rw [Real.log_le_log_iff (mul_pos a2 a3) (mul_pos a4 a1)] at hlog
  linarith

theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (Y : Set X) (hY : IsCompact Y) (hoY : o ∈ Y) (hOIE : HasOIE v vt tl th Y)
    (t : ℝ) (ht : t ∈ Ioo tl th) (c : Measure X) (hc : IsProbabilityMeasure c)
    (hcov : ∀ x : X, ∃ a : Measure X, IsLotteryOn Y a ∧ lotteryValue v a t = v x t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s) :
    ∃ a ∈ adjLotteries (surplusLE v tl th) Y, lotteryValue v a t = lotteryValue v c t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ lotteryValue v c s := by
  obtain ⟨S, ξ, hYS, hLT, hMono, hTri⟩ := hOIE
  have htI : t ∈ Icc tl th := Ioo_subset_Icc_self ht
  have hct : Continuous (fun x => v x t) := oie_cover_aux_cont hM htI
  have hcontv : ∀ x, ContinuousOn (v x) (Icc tl th) := fun x r hr =>
    (hM.2.2.2.2.2.1 x r hr).continuousWithinAt
  have hidx : ∀ y ∈ Y, ∃ p ∈ S, ξ p = y := by
    intro y hy; rw [hYS] at hy; exact hy
  have hlt_idx : ∀ p ∈ S, ∀ q ∈ S, v (ξ p) t < v (ξ q) t → p < q := by
    intro p hp q hq h
    by_contra hpq
    rcases (not_lt.1 hpq).lt_or_eq with h' | h'
    · linarith [hLT q hq p hp h' t ht]
    · rw [h'] at h; exact lt_irrefl _ h
  have hinj : ∀ y ∈ Y, ∀ y' ∈ Y, v y t = v y' t → y = y' := by
    intro y hy y' hy' h
    obtain ⟨p, hp, rfl⟩ := hidx y hy
    obtain ⟨q, hq, rfl⟩ := hidx y' hy'
    rcases lt_trichotomy p q with h' | h' | h'
    · linarith [hLT p hp q hq h' t ht]
    · rw [h']
    · linarith [hLT q hq p hp h' t ht]
  have hgrow : ∀ y ∈ Y, ∀ y' ∈ Y, v y t < v y' t → ∀ s ∈ Icc tl th, t ≤ s →
      v y' t - v y t ≤ v y' s - v y s := by
    intro y hy y' hy' h s hs hts
    obtain ⟨p, hp, rfl⟩ := hidx y hy
    obtain ⟨q, hq, rfl⟩ := hidx y' hy'
    exact hMono p hp q hq (hlt_idx p hp q hq h) htI hs hts
  have hK : ∀ y1 ∈ Y, ∀ y2 ∈ Y, ∀ y3 ∈ Y, v y1 t < v y2 t → v y2 t < v y3 t →
      ∀ s ∈ Icc tl th, t ≤ s →
      (v y2 s - v y1 s) * (v y3 t - v y2 t) ≤ (v y3 s - v y2 s) * (v y2 t - v y1 t) := by
    intro y1 h1 y2 h2 y3 h3 h12 h23 s hs hts
    obtain ⟨p1, hp1, rfl⟩ := hidx y1 h1
    obtain ⟨p2, hp2, rfl⟩ := hidx y2 h2
    obtain ⟨p3, hp3, rfl⟩ := hidx y3 h3
    have l12 := hlt_idx p1 hp1 p2 hp2 h12
    have l23 := hlt_idx p2 hp2 p3 hp3 h23
    exact oie_cover_aux_ratio hM ht hs hts h12 h23 (hMono p1 hp1 p2 hp2 l12)
      (hMono p2 hp2 p3 hp3 l23) (hTri p1 hp1 p2 hp2 p3 hp3 l12 l23)
  have hle : ∀ y ∈ Y, ∀ y' ∈ Y, v y t < v y' t → surplusLE v tl th y y' := by
    intro y hy y' hy' h r hr
    obtain ⟨p, hp, rfl⟩ := hidx y hy
    obtain ⟨q, hq, rfl⟩ := hidx y' hy'
    have hpq := hlt_idx p hp q hq h
    have hcl := ((hcontv (ξ q)).sub (hcontv (ξ p))).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Ici (a := (0:ℝ)))
    have hsub : Ioo tl th ⊆
        Icc tl th ∩ (fun r => v (ξ q) r - v (ξ p) r) ⁻¹' Ici 0 := fun r hr' =>
      ⟨Ioo_subset_Icc_self hr', by
        simp only [mem_preimage, mem_Ici]; linarith [hLT p hp q hq hpq r hr']⟩
    have h2 := closure_minimal hsub hcl
    rw [closure_Ioo hM.1.ne] at h2
    have h3 := (h2 hr).2
    simp only [mem_preimage, mem_Ici] at h3
    linarith
  have := hc
  set z := lotteryValue v c t with hz
  have hlift : ∀ s ∈ Icc tl th, t ≤ s → ∀ A B : ℝ, (∀ y ∈ Y, A + B * v y t ≤ v y s) →
      A + B * z ≤ lotteryValue v c s := by
    intro s hs hts A B hAB
    have hcs := oie_cover_aux_cont hM hs
    have hx : ∀ x, A + B * v x t ≤ v x s := by
      intro x
      obtain ⟨a, ⟨ha1, ha2⟩, hat, has⟩ := hcov x
      have := ha1
      have h1 := oie_cover_aux_affine hct hcs a Y (mem_ae_iff.2 ha2) A B hAB
      have h2 := has s hs hts
      unfold lotteryValue at hat h2
      rw [hat] at h1
      linarith
    exact oie_cover_aux_affine hct hcs c univ (ae_of_all _ fun x => mem_univ x) A B
      (fun x _ => hx x)
  set Kt := (fun y => v y t) '' Y with hKt
  have hKc : IsCompact Kt := hY.image hct
  have hKne : Kt.Nonempty := ⟨_, mem_image_of_mem _ hoY⟩
  obtain ⟨m0, hm0⟩ := hKc.exists_isLeast hKne
  obtain ⟨M0, hM0⟩ := hKc.exists_isGreatest hKne
  have hxb : ∀ x, m0 ≤ v x t ∧ v x t ≤ M0 := by
    intro x
    obtain ⟨a, ⟨ha1, ha2⟩, hat, -⟩ := hcov x
    have := ha1
    unfold lotteryValue at hat
    have h1 := oie_cover_aux_affine hct hct a Y (mem_ae_iff.2 ha2) m0 0
      (fun y hy => by simpa using hm0.2 (mem_image_of_mem _ hy))
    have h2 := oie_cover_aux_affine (g := fun _ => M0) hct continuous_const a Y
      (mem_ae_iff.2 ha2) 0 1 (fun y hy => by simpa using hM0.2 (mem_image_of_mem _ hy))
    simp at h1 h2
    constructor <;> linarith
  have hzb : m0 ≤ z ∧ z ≤ M0 := by
    have h1 := oie_cover_aux_affine hct hct c univ (ae_of_all _ fun x => mem_univ x) m0 0
      (fun y _ => by simpa using (hxb y).1)
    have h2 := oie_cover_aux_affine (g := fun _ => M0) hct continuous_const c univ
      (ae_of_all _ fun x => mem_univ x) 0 1 (fun y _ => by simpa using (hxb y).2)
    simp at h1 h2
    exact ⟨h1, h2⟩
  have hKl : IsCompact (Kt ∩ Iic z) := hKc.inter_right isClosed_Iic
  obtain ⟨zl, ⟨hzlK, hzlz⟩, hzlmax⟩ := hKl.exists_isGreatest ⟨m0, hm0.1, hzb.1⟩
  have hKu : IsCompact (Kt ∩ Ici z) := hKc.inter_right isClosed_Ici
  obtain ⟨zu, ⟨hzuK, hzuz⟩, hzumin⟩ := hKu.exists_isLeast ⟨M0, hM0.1, hzb.2⟩
  have hgap : ∀ y ∈ Y, v y t ≤ zl ∨ zu ≤ v y t := by
    intro y hy
    rcases le_total (v y t) z with h | h
    · exact Or.inl (hzlmax ⟨mem_image_of_mem _ hy, h⟩)
    · exact Or.inr (hzumin ⟨mem_image_of_mem _ hy, h⟩)
  obtain ⟨yl, hyl, hylz⟩ := hzlK
  obtain ⟨yu, hyu, hyuz⟩ := hzuK
  have hylz' : v yl t = zl := hylz
  have hyuz' : v yu t = zu := hyuz
  have hzlz' : zl ≤ z := hzlz
  have hzuz' : z ≤ zu := hzuz
  rcases lt_or_eq_of_le (hzlz'.trans hzuz') with hlt | heq
  · -- non-degenerate case: a genuine two-point lottery
    have hd : 0 < zu - zl := sub_pos.2 hlt
    have hα0 : 0 ≤ (z - zl) / (zu - zl) := div_nonneg (by linarith) hd.le
    have hα1 : (z - zl) / (zu - zl) ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨pairLottery yl yu ((z - zl) / (zu - zl)), ⟨yl, yu, (z - zl) / (zu - zl),
      ⟨hyl, hyu, hle yl hyl yu hyu (by rw [hylz', hyuz']; exact hlt), ?_⟩, ⟨hα0, hα1⟩, rfl⟩, ?_, ?_⟩
    · intro w hw h1 h2
      have a1 := h1 t htI
      have a2 := h2 t htI
      rcases hgap w hw with h | h
      · left; exact hinj w hw yl hyl (by linarith)
      · right; exact hinj w hw yu hyu (by linarith)
    · show ∫ x, v x t ∂(pairLottery yl yu ((z - zl) / (zu - zl))) = z
      rw [oie_cover_aux_pair hct yl yu hα0 hα1, hylz', hyuz']
      field_simp; ring
    · intro s hs hts
      have hcs := oie_cover_aux_cont hM hs
      have hmd : (v yu s - v yl s) / (zu - zl) * (zu - zl) = v yu s - v yl s :=
        div_mul_cancel₀ _ hd.ne'
      have hαd : (z - zl) / (zu - zl) * (zu - zl) = z - zl := div_mul_cancel₀ _ hd.ne'
      set m := (v yu s - v yl s) / (zu - zl) with hm
      set α := (z - zl) / (zu - zl) with hα
      have key := hlift s hs hts (v yl s - m * zl) m ?_
      · show ∫ x, v x s ∂(pairLottery yl yu α) ≤ ∫ x, v x s ∂c
        rw [oie_cover_aux_pair hcs yl yu hα0 hα1]
        have e1 : α * (v yu s - v yl s) = m * (z - zl) := by
          rw [← hmd, ← hαd]; ring
        have e : (1 - α) * v yl s + α * v yu s = v yl s - m * zl + m * z := by linarith
        rw [e]; exact key
      · intro y hy
        rcases hgap y hy with h | h
        · rcases h.lt_or_eq with h | h
          · have h4 := hK y hy yl hyl yu hyu (by rw [hylz']; exact h)
              (by rw [hylz', hyuz']; exact hlt) s hs hts
            rw [hylz', hyuz', ← hmd] at h4
            nlinarith
          · rw [hinj y hy yl hyl (by rw [h, hylz']), hylz']; linarith
        · rcases h.lt_or_eq with h | h
          · have h4 := hK yl hyl yu hyu y hy (by rw [hylz', hyuz']; exact hlt)
              (by rw [hyuz']; exact h) s hs hts
            rw [hylz', hyuz', ← hmd] at h4
            nlinarith
          · rw [hinj y hy yu hyu (by rw [← h, hyuz']), hyuz']; nlinarith
  · -- degenerate case: a Dirac lottery at the element `yl` with value `z`
    have hzl : zl = z := le_antisymm hzlz' (heq ▸ hzuz')
    have hy0 : v yl t = z := hylz'.trans hzl
    refine ⟨pairLottery yl yl 0, ⟨yl, yl, 0, ⟨hyl, hyl, fun r _ => le_rfl, ?_⟩,
      ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_, ?_⟩
    · intro w hw h1 h2
      left; exact hinj w hw yl hyl (le_antisymm (h2 t htI) (h1 t htI))
    · show ∫ x, v x t ∂(pairLottery yl yl 0) = z
      rw [oie_cover_aux_pair hct yl yl le_rfl zero_le_one, hy0]; ring
    · intro s hs hts
      have hcs := oie_cover_aux_cont hM hs
      show ∫ x, v x s ∂(pairLottery yl yl 0) ≤ ∫ x, v x s ∂c
      rw [oie_cover_aux_pair hcs yl yl le_rfl zero_le_one]
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      by_cases habove : ∃ y ∈ Y, z < v y t
      · obtain ⟨y', hy', hy'z⟩ := habove
        set U := {R : ℝ | ∃ y ∈ Y, z < v y t ∧ R = (v y s - v yl s) / (v y t - z)} with hU
        have hUne : U.Nonempty := ⟨_, y', hy', hy'z, rfl⟩
        have hUbdd : BddBelow U := by
          refine ⟨0, ?_⟩
          rintro R ⟨y, hy, hyz, rfl⟩
          have := hgrow yl hyl y hy (by rw [hy0]; exact hyz) s hs hts
          exact div_nonneg (by linarith) (by linarith)
        have key := hlift s hs hts (v yl s - sInf U * z) (sInf U) ?_
        · show v yl s ≤ lotteryValue v c s
          linarith
        intro y hy
        rcases lt_trichotomy (v y t) z with h | h | h
        · have hr : (v yl s - v y s) / (z - v y t) ≤ sInf U := by
            apply le_csInf hUne
            rintro R ⟨y'', hy'', hy''z, rfl⟩
            rw [div_le_div_iff₀ (by linarith) (by linarith)]
            have h4 := hK y hy yl hyl y'' hy'' (by rw [hy0]; exact h) (by rw [hy0]; exact hy''z)
              s hs hts
            rw [hy0] at h4; linarith
          rw [div_le_iff₀ (by linarith)] at hr
          linarith
        · rw [hinj y hy yl hyl (h.trans hy0.symm), hy0]; linarith
        · have hr : sInf U ≤ (v y s - v yl s) / (v y t - z) := csInf_le hUbdd ⟨y, hy, h, rfl⟩
          rw [le_div_iff₀ (by linarith)] at hr
          linarith
      · push Not at habove
        have hxle : ∀ x, v x t ≤ z := by
          intro x
          obtain ⟨a, ⟨ha1, ha2⟩, hat, -⟩ := hcov x
          have := ha1
          have h1 := oie_cover_aux_affine (g := fun _ => z) hct continuous_const a Y
            (mem_ae_iff.2 ha2) 0 1 (fun y hy => by simpa using habove y hy)
          unfold lotteryValue at hat
          simp at h1; linarith
        have hcae : ∀ᵐ x ∂c, v x t = z := oie_cover_aux_aeeq hct c z (ae_of_all _ hxle) rfl
        have hxs : ∀ x, v x t = z → v yl s ≤ v x s := by
          intro x hx
          obtain ⟨a, ⟨ha1, ha2⟩, hat, has⟩ := hcov x
          have := ha1
          have hYa : ∀ᵐ y ∂a, y ∈ Y := mem_ae_iff.2 ha2
          have haeq := oie_cover_aux_aeeq hct a z (hYa.mono fun y hy => habove y hy)
            (by rw [← hx]; exact hat)
          have hval : ∫ y, v y s ∂a = v yl s := by
            have h5 : ∀ᵐ y ∂a, v y s = v yl s := by
              filter_upwards [hYa, haeq] with y hy hyz
              rw [hinj y hy yl hyl (hyz.trans hy0.symm)]
            rw [integral_congr_ae h5]; simp
          have h6 := has s hs hts
          unfold lotteryValue at h6
          linarith
        show v yl s ≤ ∫ x, v x s ∂c
        calc v yl s = ∫ _x, v yl s ∂c := by simp
          _ ≤ ∫ x, v x s ∂c := integral_mono_ae (integrable_const _) (oie_cover_aux_int hcs c)
              (hcae.mono fun x hx => hxs x hx)
