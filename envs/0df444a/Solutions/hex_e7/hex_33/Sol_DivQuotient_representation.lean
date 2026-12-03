-- Prove2me | solution 1 for DivQuotient.representation
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-03T02:46:29.092321+00:00
-- url     : https://prove2.me/submissions/f90f1dca-3095-4d66-bf2b-b98b71273251

import Mathlib
import Definitions.hex_fe.hex_ad.Def_DivQuotient_ProofObjects

open MeasureTheory Filter Topology DivQuotient

private theorem const_mono' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℝ} (h : a ≤ b) : Lp.const ⊤ P a ≤ Lp.const ⊤ P b := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_const (p := ⊤) (μ := P) (c := a),
    Lp.coeFn_const (p := ⊤) (μ := P) (c := b)] with x ha hb
  simpa only [ha, hb, Function.const_apply] using h

private theorem gap_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Lp ℝ ⊤ P} {c : ℝ} (hc : 0 ≤ c)
    (h : A - Lp.const ⊤ P c ≤ B) : ‖Lp.posPart (A - B)‖ ≤ c := by
  have hle : A - B ≤ Lp.const ⊤ P c := by
    rw [sub_le_iff_le_add] at h ⊢
    rwa [add_comm]
  have bound : ∀ᵐ x ∂P, ‖Lp.posPart (A - B) x‖ ≤ c := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hle, Lp.coeFn_const (p := ⊤) (μ := P) (c := c),
      Lp.coeFn_posPart (A - B)] with x hx hcx hp
    rw [hp, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le _ hc
    simpa only [hcx, Function.const_apply] using hx
  simpa using Lp.norm_le_of_ae_bound hc bound

private theorem Rlim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) (X : Fin n → Lp ℝ ⊤ P) :
    Tendsto (fun c : ℝ => Rmap φ D (S (phiCenter φ X) - Lp.const ⊤ P c)) (𝓝[>] 0)
      (𝓝 (Rmap φ D (S (phiCenter φ X)))) := by
  classical
  let A := S (phiCenter φ X)
  have monoR : Monotone (Rmap φ D) := fun _ _ h =>
    le_iInf₂ (fun W hW => iInf₂_le W (h.trans hW))
  have hDX (W : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ W) = D W := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI W (fun i => -φ (W i))
  have hc (Z : Lp ℝ ⊤ P) : φ (Z - Lp.const ⊤ P (φ Z)) = 0 := by
    simpa [sub_eq_add_neg] using hφ.2.1 Z (-φ Z)
  have hA : Rmap φ D A ≤ D X := by unfold Rmap; apply iInf₂_le X; exact le_rfl
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨b, hdb, hb⟩ := exists_between hd
    let u (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hu (k : ℕ) : 0 < u k := by dsimp [u]; positivity
    have step : ∃ k, d < Rmap φ D (A - Lp.const ⊤ P (u k)) := by
      by_contra! hn
      have witnesses (k : ℕ) : ∃ W, A - Lp.const ⊤ P (u k) ≤ S (phiCenter φ W) ∧ D W < b := by
        have h := (hn k).trans_lt hdb
        unfold Rmap at h
        obtain ⟨W, hw⟩ := iInf_lt_iff.mp h
        obtain ⟨hW, hbW⟩ := iInf_lt_iff.mp hw
        exact ⟨W, hW, hbW⟩
      choose W hW hw using witnesses
      have hlim : Tendsto (fun k => ‖Lp.posPart (A - S (phiCenter φ (W k)))‖)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ => norm_nonneg _) (fun k => gap_bound (hu k).le (hW k))
          tendsto_one_div_add_atTop_nhds_zero_nat
      have he := hC (fun k => phiCenter φ (W k)) (phiCenter φ X)
        (fun k i => (hc _).trans (hc _).symm) hlim b (by rw [hDX]; exact hb.trans_le hA)
      obtain ⟨k, hk⟩ := he.exists
      exact (hw k).not_ge (hk.le.trans_eq (hDX _))
    obtain ⟨k, hk⟩ := step
    filter_upwards [(gt_mem_nhds (hu k)).filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with c hc'
    exact hk.trans_le (monoR (sub_le_sub_left (const_mono' (le_of_lt (show c < u k from hc'))) A))
  · intro d hd
    filter_upwards [self_mem_nhdsWithin] with c hc'
    have hz : 0 ≤ Lp.const ⊤ P c := by
      simpa using (const_mono' (P := P) (le_of_lt (show 0 < c from hc')))
    exact (monoR (sub_le_self A hz)).trans_lt hd

private theorem Rcenter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ X Y : Fin n → Lp ℝ ⊤ P, S (phiCenter φ X) = S (phiCenter φ Y) → D X = D Y) ∧
      ∀ X : Fin n → Lp ℝ ⊤ P, Rmap φ D (S (phiCenter φ X)) = D X := by
  have hc (Z : Lp ℝ ⊤ P) : φ (Z - Lp.const ⊤ P (φ Z)) = 0 := by
    simpa [sub_eq_add_neg] using hφ.2.1 Z (-φ Z)
  have hD (X : Fin n → Lp ℝ ⊤ P) : D (phiCenter φ X) = D X := by
    unfold phiCenter
    simpa only [sub_eq_add_neg, map_neg] using hLI X (fun i => -φ (X i))
  have cmp (X Y : Fin n → Lp ℝ ⊤ P) (h : S (phiCenter φ X) ≤ S (phiCenter φ Y)) : D X ≤ D Y := by
    rw [← hD X, ← hD Y]
    exact hR _ _ (fun i => (hc _).trans (hc _).symm) h
  refine ⟨fun X Y h => le_antisymm (cmp X Y h.le) (cmp Y X h.ge), ?_⟩
  intro X
  unfold Rmap
  exact le_antisymm (by apply iInf₂_le X; exact le_rfl) (le_iInf₂ (fun Y h => cmp X Y h))

private theorem Rprops {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ (l : ℝ) (X : Lp ℝ ⊤ P), 0 < l → Rmap φ D (l • X) = Rmap φ D X) ∧
      (∀ X Y : Lp ℝ ⊤ P, X ≤ Y → Rmap φ D X ≤ Rmap φ D Y) ∧
      Rmap φ D 0 = 0 := by
  have zeroφ : φ 0 = 0 := by
    have h := hφ.2.2 2 0 (by norm_num)
    rw [smul_zero] at h
    linarith
  have scale (l : ℝ) (hl : 0 < l) (W : Fin n → Lp ℝ ⊤ P) :
      S (phiCenter φ (l • W)) = l • S (phiCenter φ W) := by
    unfold S
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [phiCenter, Pi.smul_apply, hφ.2.2 l _ hl, smul_sub]
    rfl
  have shrink (l : ℝ) (hl : 0 < l) (X : Lp ℝ ⊤ P) :
      Rmap φ D (l • X) ≤ Rmap φ D X := by
    unfold Rmap
    refine le_iInf₂ fun W h => ?_
    have h' : l • X ≤ S (phiCenter φ (l • W)) := by
      rw [scale l hl]
      apply (Lp.coeFn_le _ _).mp
      filter_upwards [(Lp.coeFn_le _ _).mpr h, Lp.coeFn_smul l X,
        Lp.coeFn_smul l (S (phiCenter φ W))] with x hx h1 h2
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hx hl.le
    exact (iInf₂_le (l • W) h').trans_eq (hSI l W hl)
  refine ⟨?_, ?_, ?_⟩
  · intro l X hl
    refine le_antisymm (shrink l hl X) ?_
    simpa [smul_smul, ne_of_gt hl] using shrink l⁻¹ (inv_pos.mpr hl) (l • X)
  · intro X Y h
    unfold Rmap
    exact le_iInf₂ (fun W hW => iInf₂_le W (h.trans hW))
  · unfold Rmap
    refine le_antisymm ((iInf₂_le (0 : Fin n → Lp ℝ ⊤ P) ?_).trans_eq hN.1) (le_iInf₂ (fun W _ => hNonneg W))
    simp [S, phiCenter, zeroφ]

private theorem upperCash {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Lp ℝ ⊤ P) : ∃ m : ℝ, X ≤ Lp.const ⊤ P m := by
  let m := lpNorm X ⊤ P
  refine ⟨m, (Lp.coeFn_le _ _).mp ?_⟩
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp X), Lp.coeFn_const (p := ⊤) (μ := P) (c := m)]
    with x hx hm
  rw [hm]
  exact (le_abs_self _).trans hx

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (φ : Lp ℝ ⊤ P → ℝ) (hφ : IsMCP φ) (D : (Fin n → Lp ℝ ⊤ P) → EReal)
    (hNonneg : AxNonneg D) (hLI : AxLI D) (hSI : AxSI D) (hR : AxR φ D) (hN : AxN φ D)
    (hC : AxCLsc φ D) :
    (∀ β : ℝ, 0 < β → IsExtMCP (rhoBeta φ D β)) ∧
      (∀ β γ : ℝ, 0 < β → β ≤ γ → ∀ X, rhoBeta φ D γ X ≤ rhoBeta φ D β X) ∧
      ∀ X : Fin n → Lp ℝ ⊤ P,
        D X = ⨅ β ∈ {β : ℝ | 0 < β ∧ rhoBeta φ D β (S X) ≤ ∑ i, (φ (X i) : EReal)},
          (β : EReal) := by
  classical
  obtain ⟨scale, monoR, zeroR⟩ := Rprops φ hφ D hNonneg hLI hSI hR hN hC
  have rc := (Rcenter φ hφ D hNonneg hLI hSI hR hN hC).2
  have admiss (β : ℝ) (X : Lp ℝ ⊤ P) (m : ℝ)
      (hm : Rmap φ D (X - Lp.const ⊤ P m) ≤ β) : rhoBeta φ D β X ≤ (m : EReal) := by
    unfold rhoBeta
    apply iInf₂_le m
    exact hm
  have lower (β : ℝ) (X : Lp ℝ ⊤ P) (a : EReal)
      (ha : ∀ m : ℝ, Rmap φ D (X - Lp.const ⊤ P m) ≤ β → a ≤ (m : EReal)) : a ≤ rhoBeta φ D β X :=
    le_iInf₂ ha
  refine ⟨?_, ?_, ?_⟩
  · intro β hβ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      obtain ⟨m, hm⟩ := upperCash X
      exact ne_top_of_le_ne_top (EReal.coe_ne_top m) (admiss _ _ m
        ((monoR _ _ (sub_nonpos.mpr hm)).trans (by rw [zeroR]; exact_mod_cast hβ.le)))
    · intro X Y h
      apply lower
      intro m hm
      exact admiss _ _ _ ((monoR _ _ (sub_le_sub_right h _)).trans hm)
    · intro X c
      apply le_antisymm
      · apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mp
        apply lower
        intro m hm
        apply (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mpr
        apply admiss _ _ (m+c)
        simpa only [map_add, add_sub_add_right_eq_sub] using hm
      · apply lower
        intro m hm
        apply (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))).mp
        apply admiss _ _ (m-c)
        simpa only [map_sub, sub_sub_eq_add_sub] using hm
    · intro l X hl
      have hl' : 0 < (l : EReal) := by exact_mod_cast hl
      have tr (m : ℝ) : Rmap φ D (l • X - Lp.const ⊤ P (l*m)) = Rmap φ D (X - Lp.const ⊤ P m) := by
        convert scale l (X - Lp.const ⊤ P m) hl using 2
        rw [smul_sub]
        rfl
      apply le_antisymm
      · apply (EReal.div_le_iff_le_mul hl' (EReal.coe_ne_top l)).mp
        apply lower
        intro m hm
        apply (EReal.div_le_iff_le_mul hl' (EReal.coe_ne_top l)).mpr
        apply admiss _ _ (l*m)
        rwa [tr]
      · apply lower
        intro m hm
        rw [mul_comm]
        apply (EReal.le_div_iff_mul_le hl' (EReal.coe_ne_top l)).mp
        rw [← EReal.coe_div]
        apply admiss
        rw [← tr (m/l), show l * (m/l) = m by field_simp]
        exact hm
  · intro β γ _ h X
    apply lower
    intro m hm
    exact admiss _ _ _ (hm.trans (by exact_mod_cast h))
  · intro X
    let t : ℝ := ∑ i, φ (X i)
    let A := S (phiCenter φ X)
    have hA : A = S X - Lp.const ⊤ P t := by
      simp [A, S, phiCenter, t, Finset.sum_sub_distrib, map_sum]
    have ht : (t : EReal) = ∑ i, (φ (X i) : EReal) := by
      let f : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
      exact map_sum f _ _
    have hRC : Rmap φ D A = D X := rc X
    apply le_antisymm
    · refine le_iInf₂ fun β hβ => ?_
      obtain ⟨hp, hr⟩ := hβ
      rw [← ht] at hr
      rw [← hRC]
      apply le_of_tendsto (Rlim φ hφ D hNonneg hLI hSI hR hN hC X)
      filter_upwards [self_mem_nhdsWithin] with c hc
      have hc' : 0 < c := hc
      have hlt : rhoBeta φ D β (S X) < ((t+c : ℝ) : EReal) :=
        hr.trans_lt (by exact_mod_cast lt_add_of_pos_right t hc')
      unfold rhoBeta at hlt
      obtain ⟨m, hm⟩ := iInf_lt_iff.mp hlt
      obtain ⟨hmem, hmc⟩ := iInf_lt_iff.mp hm
      change Rmap φ D (A - Lp.const ⊤ P c) ≤ (β : EReal)
      apply (monoR _ _ ?_).trans hmem
      rw [hA, sub_sub, ← map_add]
      exact sub_le_sub_left (const_mono' (by exact_mod_cast hmc.le)) _
    · by_contra! bad
      obtain ⟨β, hLo, hHi⟩ := EReal.exists_between_coe_real bad
      have hpos : 0 < β := by exact_mod_cast (hNonneg X).trans_lt hLo
      have hr : rhoBeta φ D β (S X) ≤ ∑ i, (φ (X i) : EReal) := by
        rw [← ht]
        apply admiss
        rw [← hA, hRC]
        exact hLo.le
      exact hHi.not_ge (by apply iInf₂_le β; exact ⟨hpos, hr⟩)
