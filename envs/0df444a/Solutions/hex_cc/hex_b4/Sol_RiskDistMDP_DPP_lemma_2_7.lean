-- Prove2me | solution 1 for RiskDistMDP.DPP.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:23:08.600541+00:00
-- url     : https://prove2.me/submissions/dc9b214c-1a1a-4bde-88a1-09f72c54b627

import Mathlib
import Definitions.hex_53.hex_a2.Def_RiskDistMDP_DPP_IsInfoSetting
import Definitions.hex_ec.hex_9f.Def_RiskDistMDP_DPP_Assumption26
import Definitions.hex_43.hex_2d.Def_RiskDistMDP_DPP_drm

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open RiskDistMDP.DPP

namespace RDAux

lemma inPb_dirac (c : ℝ) : InPb (Measure.dirac c) := by
  refine ⟨inferInstance, ⌈|c|⌉₊, ?_⟩
  rw [Measure.dirac_apply' _ (measurableSet_Icc.compl)]
  have : c ∈ Icc (-(⌈|c|⌉₊:ℝ)) ⌈|c|⌉₊ := abs_le.mp (Nat.le_ceil |c|)
  simp [this]

lemma dirac_shift (c : ℝ) : (Measure.dirac (0:ℝ)).map (fun r => r + c) = Measure.dirac c := by
  have h := Measure.map_dirac (f := fun r : ℝ => r + c) (0:ℝ)
  simpa using h

lemma sigma_dirac {σ : Measure ℝ → EReal} (hσ : IsDistRiskMeasure σ) (c : ℝ) :
    σ (Measure.dirac c) = σ (Measure.dirac 0) + (c:EReal) := by
  rw [← dirac_shift c]; exact hσ.2.1 _ (inPb_dirac 0) c

lemma sigma_le {σ : Measure ℝ → EReal} (hσ : IsDistRiskMeasure σ) {μ : Measure ℝ} (hμ : InPb μ)
    (M : ℝ) (h : μ (Ioi M) = 0) : σ μ ≤ σ (Measure.dirac 0) + (M:EReal) := by
  rw [← sigma_dirac hσ]
  refine hσ.2.2.1 μ _ hμ (inPb_dirac M) (fun r => ?_)
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  haveI := hμ.1
  by_cases hr : M ≤ r
  · have h1 : μ (Iic r)ᶜ = 0 :=
      measure_mono_null (by intro y hy; simp at hy ⊢; linarith) h
    rw [(prob_compl_eq_zero_iff measurableSet_Iic).mp h1]
    exact Set.indicator_le_self' (by simp) _ |>.trans (by simp)
  · have : M ∉ Iic r := by simpa using hr
    simp [this]

lemma sigma_ge {σ : Measure ℝ → EReal} (hσ : IsDistRiskMeasure σ) {μ : Measure ℝ} (hμ : InPb μ)
    (M : ℝ) (h : μ (Iio M) = 0) : σ (Measure.dirac 0) + (M:EReal) ≤ σ μ := by
  rw [← sigma_dirac hσ]
  refine hσ.2.2.1 _ μ (inPb_dirac M) hμ (fun r => ?_)
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  haveI := hμ.1
  by_cases hr : M ≤ r
  · have : M ∈ Iic r := hr
    simp [this, prob_le_one]
  · have : μ (Iic r) = 0 :=
      measure_mono_null (by intro y hy; simp at hy ⊢; rw [not_le] at hr; linarith) h
    simp [this]

lemma inPb_of_null {μ : Measure ℝ} [IsProbabilityMeasure μ] (M : ℝ)
    (h : μ (Icc (-M) M)ᶜ = 0) : InPb μ := by
  refine ⟨inferInstance, ⌈M⌉₊, measure_mono_null ?_ h⟩
  have := Nat.le_ceil M
  intro y hy; simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy ⊢
  rcases hy with h1 | h1
  · left; linarith
  · right; linarith

lemma ereal_of_bounds {z : EReal} {lo hi : ℝ} (h1 : (lo:EReal) ≤ z) (h2 : z ≤ (hi:EReal)) :
    ∃ r : ℝ, z = (r:EReal) ∧ lo ≤ r ∧ r ≤ hi := by
  induction z using EReal.rec with
  | bot => exact absurd h1 (by simp)
  | coe r => exact ⟨r, rfl, EReal.coe_le_coe_iff.mp h1, EReal.coe_le_coe_iff.mp h2⟩
  | top => exact absurd h2 (by simp)


lemma Aset_meas (K : Set ℝ) (hK : MeasurableSet K) :
    MeasurableSet {μ : Measure ℝ | IsProbabilityMeasure μ ∧ μ Kᶜ = 0} := by
  have h1 : MeasurableSet {μ : Measure ℝ | μ univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  have h2 : MeasurableSet {μ : Measure ℝ | μ Kᶜ = 0} :=
    (Measure.measurable_coe hK.compl) (measurableSet_singleton 0)
  convert h1.inter h2 using 1
  ext μ; simp [isProbabilityMeasure_iff]

lemma guard_meas {𝕏 : Type*} [MeasurableSpace 𝕏] (σ : ℕ → 𝕏 → Measure ℝ → EReal)
    (hmeas : SigmaMeasurable σ) (t : ℕ) (ht : 1 ≤ t) :
    Measurable (fun p : 𝕏 × Measure ℝ => guardσ (σ t p.1) p.2) := by
  let A : ℕ → Set (Measure ℝ) :=
    fun n => {μ | IsProbabilityMeasure μ ∧ μ (Icc (-(n:ℝ)) n)ᶜ = 0}
  have hA : ∀ n, MeasurableSet (A n) := fun n => Aset_meas _ measurableSet_Icc
  let s : ℕ → Set (𝕏 × Measure ℝ) := fun n => Prod.snd ⁻¹' A n
  have hs : ∀ n, MeasurableSet (s n) := fun n => measurable_snd (hA n)
  let F : 𝕏 × Measure ℝ → EReal := fun p => σ t p.1 p.2
  have hFn : ∀ n, Measurable (fun q : s n => F q.1) := by
    intro n
    have hg : Measurable (fun q : s n => ((q.1.1, ⟨q.1.2, q.2⟩) :
        𝕏 × {μ : Measure ℝ // IsProbabilityMeasure μ ∧ μ (Icc (-(n:ℝ)) n)ᶜ = 0})) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk)
    exact (hmeas t ht _ isCompact_Icc).comp hg
  intro S hS
  have e : (fun p : 𝕏 × Measure ℝ => guardσ (σ t p.1) p.2) ⁻¹' S =
      (⋃ n, s n ∩ F ⁻¹' S) ∪ ((⋃ n, s n)ᶜ ∩ {_p | (0:EReal) ∈ S}) := by
    ext p
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, not_exists,
      mem_setOf_eq]
    by_cases h : InPb p.2
    · have hg : guardσ (σ t p.1) p.2 = σ t p.1 p.2 := by unfold guardσ; rw [if_pos h]
      obtain ⟨hp, n, hn⟩ := h
      rw [hg]; constructor
      · intro hh; left; exact ⟨n, ⟨hp, hn⟩, hh⟩
      · rintro (⟨n', -, hh⟩ | ⟨hh, -⟩)
        · exact hh
        · exact absurd (show p ∈ s n from ⟨hp, hn⟩) (hh n)
    · have hg : guardσ (σ t p.1) p.2 = 0 := by unfold guardσ; rw [if_neg h]
      rw [hg]; constructor
      · intro hh; right; exact ⟨fun n hn => h ⟨hn.1, n, hn.2⟩, hh⟩
      · rintro (⟨n', hn, hh⟩ | ⟨-, hh⟩)
        · exact absurd ⟨hn.1, n', hn.2⟩ h
        · exact hh
  rw [e]
  refine (MeasurableSet.iUnion fun n => ?_).union
    ((MeasurableSet.iUnion hs).compl.inter (MeasurableSet.const _))
  have := (hs n).subtype_image (hFn n hS)
  rwa [show (fun q : s n => F q.1) ⁻¹' S = Subtype.val ⁻¹' (F ⁻¹' S) from rfl,
    Subtype.image_preimage_coe] at this

lemma joint_meas {𝕏 : Type*} [MeasurableSpace 𝕏] {Ω : Type*} (m : MeasurableSpace Ω)
    (σ : ℕ → 𝕏 → Measure ℝ → EReal) (hmeas : SigmaMeasurable σ) (t : ℕ) (ht : 1 ≤ t)
    (κ : Ω → Measure ℝ) (hκ : @Measurable Ω _ m _ κ) :
    @Measurable (𝕏 × Ω) EReal (@Prod.instMeasurableSpace 𝕏 Ω _ m) _
      (fun p => guardσ (σ t p.1) (κ p.2)) := by
  letI := m
  exact (guard_meas σ hmeas t ht).comp (measurable_fst.prodMk (hκ.comp measurable_snd))

section rcdsec
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma rcd_meas (Pr : Measure Ω) [IsFiniteMeasure Pr] (𝒰 : ℕ → MeasurableSpace Ω) (s : ℕ)
    (Y : Ω → ℝ) : @Measurable Ω _ (𝒰 s) _ (rcd Pr (𝒰 s) Y) :=
  (@ProbabilityTheory.condDistrib Ω Ω ℝ _ _ _ mΩ (𝒰 s) Y id Pr _).measurable

lemma rcd_prob (Pr : Measure Ω) [IsFiniteMeasure Pr] (𝒰 : ℕ → MeasurableSpace Ω) (s : ℕ)
    (Y : Ω → ℝ) (ω : Ω) : IsProbabilityMeasure (rcd Pr (𝒰 s) Y ω) := by
  unfold rcd; infer_instance

lemma rcd_null (Pr : Measure Ω) [IsProbabilityMeasure Pr] (𝒰 : ℕ → MeasurableSpace Ω) (s : ℕ)
    (h𝒢 : 𝒰 s ≤ mΩ) (Y : Ω → ℝ) (hY : Measurable Y) (S : Set ℝ) (hS : MeasurableSet S)
    (h : ∀ᵐ ω ∂Pr, Y ω ∉ S) : ∀ᵐ ω ∂Pr, rcd Pr (𝒰 s) Y ω S = 0 := by
  have hid : @Measurable Ω Ω mΩ (𝒰 s) id := measurable_id'' h𝒢
  have key := ProbabilityTheory.compProd_map_condDistrib (β := Ω) (mβ := 𝒰 s) (X := id) (Y := Y)
    (μ := Pr) hY.aemeasurable
  have h2 := congrArg (fun m => m (univ ×ˢ S)) key
  rw [Measure.compProd_apply_prod MeasurableSet.univ hS,
    Measure.map_apply (hid.prodMk hY) (MeasurableSet.univ.prod hS)] at h2
  have h3 : Pr ((fun a => (id a, Y a)) ⁻¹' (univ ×ˢ S)) = 0 := by
    rw [show (fun a => (id a, Y a)) ⁻¹' (univ ×ˢ S) = {ω | Y ω ∈ S} by ext ω; simp]
    exact (measure_eq_zero_iff_ae_notMem).mpr h
  rw [h3, Measure.restrict_univ, lintegral_eq_zero_iff
    (ProbabilityTheory.Kernel.measurable_coe _ hS)] at h2
  have hid' : @AEMeasurable Ω Ω (𝒰 s) mΩ id Pr := ⟨id, hid, Filter.EventuallyEq.rfl⟩
  exact @ae_of_ae_map Ω Ω mΩ (𝒰 s) Pr id hid' _ h2

end rcdsec

/-- the sums in the bound -/
noncomputable def Bd (γ : ℝ) (β c : ℕ → ℝ) (T s : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc s T, γ ^ (r - s) * (β r + c r)

lemma Bd_self (γ : ℝ) (β c : ℕ → ℝ) (T : ℕ) : Bd γ β c T T = β T + c T := by simp [Bd]

lemma Bd_succ (γ : ℝ) (β c : ℕ → ℝ) (T s : ℕ) (h : s < T) :
    Bd γ β c T s = (β s + c s) + γ * Bd γ β c T (s + 1) := by
  unfold Bd
  have hI : Finset.Icc (s + 1) T = Finset.Ioc s T := by ext r; simp [Nat.succ_le_iff]
  rw [← Finset.Ioc_insert_left h.le, Finset.sum_insert (by simp), Nat.sub_self, pow_zero,
    one_mul, Finset.mul_sum, hI]
  congr 1
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have : r - s = (r - (s + 1)) + 1 := by have := (Finset.mem_Ioc.mp hr).1; omega
  rw [this, pow_succ]; ring

structure Hyp {𝕏 : Type*} [MeasurableSpace 𝕏] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (𝒰 : ℕ → MeasurableSpace Ω)
    (σ : ℕ → 𝕏 → Measure ℝ → EReal) (γ : ℝ) (𝔛 : ℕ → Ω → 𝕏) (Z : ℕ → Ω → ℝ)
    (c β : ℕ → ℝ) : Prop where
  h𝒰 : ∀ t, 𝒰 t ≤ mΩ
  hσ : ∀ t, 1 ≤ t → ∀ x, IsDistRiskMeasure (σ t x)
  hmeas : SigmaMeasurable σ
  hγ0 : 0 ≤ γ
  h𝔛 : ∀ t, 1 ≤ t → Measurable (𝔛 t)
  hZ : ∀ t, Measurable (Z t)
  hc : ∀ t, ∀ᵐ ω ∂Pr, |Z t ω| ≤ c t
  hβ : ∀ t, 1 ≤ t → ∀ x, ((-(β t) : ℝ) : EReal) ≤ σ t x (Measure.dirac 0) ∧
    σ t x (Measure.dirac 0) ≤ ((β t : ℝ) : EReal)

section main
variable {𝕏 : Type*} [MeasurableSpace 𝕏] {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {𝒰 : ℕ → MeasurableSpace Ω}
    {σ : ℕ → 𝕏 → Measure ℝ → EReal} {γ : ℝ} {𝔛 : ℕ → Ω → 𝕏} {Z : ℕ → Ω → ℝ}
    {c β : ℕ → ℝ}

omit [IsProbabilityMeasure Pr] in
lemma drm_lt [IsFiniteMeasure Pr] (T t : ℕ) (h : t < T) : drm σ γ Pr 𝒰 𝔛 Z T t =
    fun x ω => guardσ (σ t x) (rcd Pr (𝒰 t) (drmW σ γ Pr 𝒰 𝔛 Z T t) ω) := by
  conv_lhs => rw [drm]
  rw [dif_pos h]; rfl

omit [IsProbabilityMeasure Pr] in
lemma drm_eq [IsFiniteMeasure Pr] (T : ℕ) : drm σ γ Pr 𝒰 𝔛 Z T T =
    fun x ω => guardσ (σ T x) (rcd Pr (𝒰 T) (Z T) ω) := by
  conv_lhs => rw [drm]
  rw [dif_neg (lt_irrefl T), if_pos rfl]

lemma drm_meas (H : Hyp Pr 𝒰 σ γ 𝔛 Z c β) (T t : ℕ) (ht : 1 ≤ t) (htT : t ≤ T) :
    @Measurable (𝕏 × Ω) EReal (@Prod.instMeasurableSpace 𝕏 Ω _ (𝒰 t)) _
      (fun p => drm σ γ Pr 𝒰 𝔛 Z T t p.1 p.2) := by
  rcases lt_or_eq_of_le htT with h | h
  · rw [drm_lt T t h]
    exact joint_meas (𝒰 t) σ H.hmeas t ht _ (rcd_meas Pr 𝒰 t _)
  · subst h
    rw [drm_eq t]
    exact joint_meas (𝒰 t) σ H.hmeas t ht _ (rcd_meas Pr 𝒰 t _)

lemma drm_comp_meas (H : Hyp Pr 𝒰 σ γ 𝔛 Z c β) (T s : ℕ) (hs : 1 ≤ s) (hsT : s ≤ T) :
    Measurable (fun ω => (drm σ γ Pr 𝒰 𝔛 Z T s (𝔛 s ω) ω).toReal) := by
  have h1 := drm_meas H T s hs hsT
  have h2 : @Measurable Ω (𝕏 × Ω) mΩ (@Prod.instMeasurableSpace 𝕏 Ω _ (𝒰 s))
      (fun ω => (𝔛 s ω, ω)) := by
    refine Measurable.prodMk (H.h𝔛 s hs) ?_
    exact measurable_id'' (H.h𝒰 s)
  exact measurable_ereal_toReal.comp (h1.comp h2)

lemma drmW_meas (H : Hyp Pr 𝒰 σ γ 𝔛 Z c β) (T s : ℕ) (hsT : s < T) :
    Measurable (drmW σ γ Pr 𝒰 𝔛 Z T s) := by
  unfold drmW
  exact (H.hZ s).add ((drm_comp_meas H T (s + 1) (by omega) (by omega)).const_mul γ)

lemma step (H : Hyp Pr 𝒰 σ γ 𝔛 Z c β) (s : ℕ) (hs : 1 ≤ s) (W : Ω → ℝ) (hW : Measurable W)
    (M : ℝ) (hM : ∀ᵐ ω ∂Pr, |W ω| ≤ M) :
    ∀ᵐ ω ∂Pr, ∀ x, ∃ r : ℝ, guardσ (σ s x) (rcd Pr (𝒰 s) W ω) = (r : EReal) ∧
      |r| ≤ β s + M := by
  have h0 := rcd_null Pr 𝒰 s (H.h𝒰 s) W hW (Icc (-M) M)ᶜ measurableSet_Icc.compl
    (hM.mono fun ω h hh => hh (abs_le.mp h))
  filter_upwards [h0] with ω h x
  haveI := rcd_prob Pr 𝒰 s W ω
  have hP : InPb (rcd Pr (𝒰 s) W ω) := inPb_of_null M h
  have hg : guardσ (σ s x) (rcd Pr (𝒰 s) W ω) = σ s x (rcd Pr (𝒰 s) W ω) := by
    unfold guardσ; rw [if_pos hP]
  have hu := sigma_le (H.hσ s hs x) hP M
    (measure_mono_null (show Ioi M ⊆ (Icc (-M) M)ᶜ from fun y hy hh => absurd hh.2 (not_le.mpr hy)) h)
  have hl := sigma_ge (H.hσ s hs x) hP (-M)
    (measure_mono_null (show Iio (-M) ⊆ (Icc (-M) M)ᶜ from fun y hy hh => absurd hh.1 (not_le.mpr hy)) h)
  obtain ⟨hb1, hb2⟩ := H.hβ s hs x
  have hu' : σ s x (rcd Pr (𝒰 s) W ω) ≤ ((β s + M : ℝ) : EReal) :=
    hu.trans (by rw [EReal.coe_add]; exact add_le_add hb2 le_rfl)
  have hl' : ((-(β s + M) : ℝ) : EReal) ≤ σ s x (rcd Pr (𝒰 s) W ω) :=
    le_trans (by rw [neg_add, EReal.coe_add]; exact add_le_add hb1 le_rfl) hl
  obtain ⟨r, e, h1, h2⟩ := ereal_of_bounds hl' hu'
  exact ⟨r, hg.trans e, abs_le.mpr ⟨h1, h2⟩⟩

lemma W_bd (H : Hyp Pr 𝒰 σ γ 𝔛 Z c β) (T s : ℕ) (B : ℝ)
    (ih : ∀ᵐ ω ∂Pr, ∀ x, ∃ r : ℝ, drm σ γ Pr 𝒰 𝔛 Z T (s + 1) x ω = (r : EReal) ∧ |r| ≤ B) :
    ∀ᵐ ω ∂Pr, |drmW σ γ Pr 𝒰 𝔛 Z T s ω| ≤ c s + γ * B := by
  filter_upwards [ih, H.hc s] with ω h1 h2
  obtain ⟨r, e, hr⟩ := h1 (𝔛 (s + 1) ω)
  unfold drmW
  rw [e, EReal.toReal_coe]
  refine (abs_add_le _ _).trans (add_le_add h2 ?_)
  rw [abs_mul, abs_of_nonneg H.hγ0]
  exact mul_le_mul_of_nonneg_left hr H.hγ0

lemma drm_bd (H : Hyp Pr 𝒰 σ γ 𝔛 Z c β) (T : ℕ) : ∀ k s, 1 ≤ s → s + k = T →
    ∀ᵐ ω ∂Pr, ∀ x, ∃ r : ℝ, drm σ γ Pr 𝒰 𝔛 Z T s x ω = (r : EReal) ∧
      |r| ≤ Bd γ β c T s := by
  intro k
  induction k with
  | zero =>
    intro s hs hk
    have : s = T := by omega
    subst this
    rw [drm_eq s, Bd_self]
    exact step H s hs (Z s) (H.hZ s) (c s) (H.hc s)
  | succ k ih =>
    intro s hs hk
    have hsT : s < T := by omega
    rw [drm_lt T s hsT, Bd_succ γ β c T s hsT]
    have hWb := W_bd H T s _ (ih (s + 1) (by omega) (by omega))
    have := step H s hs _ (drmW_meas H T s hsT) _ hWb
    filter_upwards [this] with ω h x
    obtain ⟨r, e, hr⟩ := h x
    exact ⟨r, e, by linarith⟩

lemma final_bd (H : Hyp Pr 𝒰 σ γ 𝔛 Z c β) (hβ0 : ∀ t, 0 ≤ β t) (T t : ℕ) (ht : 0 < t)
    (htT : t < T) :
    (∀ᵐ ω ∂Pr, ∀ x, drm σ γ Pr 𝒰 𝔛 Z T (t + 1) x ω ≠ ⊤ ∧
      drm σ γ Pr 𝒰 𝔛 Z T (t + 1) x ω ≠ ⊥) ∧
    (∀ᵐ ω ∂Pr, |drmW σ γ Pr 𝒰 𝔛 Z T t ω| ≤ Bd γ β c T t) := by
  have ih := drm_bd H T (T - (t + 1)) (t + 1) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · filter_upwards [ih] with ω h x
    obtain ⟨r, e, -⟩ := h x
    rw [e]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  · filter_upwards [W_bd H T t _ ih] with ω h
    rw [Bd_succ γ β c T t htT]
    linarith [hβ0 t]

end main
end RDAux

open RDAux in
theorem solution {𝕏 : Type*} [TopologicalSpace 𝕏] [PolishSpace 𝕏] [MeasurableSpace 𝕏] [BorelSpace 𝕏]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (ℱ 𝒢 : ℕ → MeasurableSpace Ω) (hinfo : IsInfoSetting Pr ℱ 𝒢)
    (σ : ℕ → 𝕏 → Measure ℝ → EReal) (hσ : ∀ t, 1 ≤ t → ∀ x, IsDistRiskMeasure (σ t x))
    (hmeas : SigmaMeasurable σ) (bσ : ℕ → ℝ) (hb : SigmaBounded σ bσ)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (𝔛 : ℕ → Ω → 𝕏) (h𝔛 : ∀ t, 1 ≤ t → Measurable[ℱ t] (𝔛 t))
    (Z : ℕ → Ω → ℝ) (hZ : ∀ t, Measurable (Z t)) (c : ℕ → ℝ) (hc : ∀ t, ∀ᵐ ω ∂Pr, |Z t ω| ≤ c t)
    (t T : ℕ) (ht : 0 < t) (htT : t < T) :
    Measurable[@Prod.instMeasurableSpace 𝕏 Ω _ (decInfo ℱ 𝒢 t)]
        (fun p : 𝕏 × Ω => drm σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T t p.1 p.2) ∧
    (∀ᵐ ω ∂Pr, ∀ x, drm σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T (t + 1) x ω ≠ ⊤ ∧ drm σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T (t + 1) x ω ≠ ⊥) ∧
    (∀ᵐ ω ∂Pr, |drmW σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T t ω| ≤
      ∑ r ∈ Finset.Icc t T, γ ^ (r - t) * (bσ r + c r)) ∧
    (FamilyNormalized σ → ∀ᵐ ω ∂Pr, |drmW σ γ Pr (decInfo ℱ 𝒢) 𝔛 Z T t ω| ≤
      ∑ r ∈ Finset.Icc t T, γ ^ (r - t) * c r) := by
  have h𝒰 : ∀ s, decInfo ℱ 𝒢 s ≤ mΩ := by
    intro s
    unfold decInfo
    split_ifs
    · exact bot_le
    · exact sup_le (hinfo.G_le _) (hinfo.F_le _)
  have h𝔛' : ∀ s, 1 ≤ s → Measurable (𝔛 s) := fun s hs => (h𝔛 s hs).mono (hinfo.F_le s) le_rfl
  have H1 : Hyp Pr (decInfo ℱ 𝒢) σ γ 𝔛 Z c (fun s => if 1 ≤ s then bσ s else 0) :=
    { h𝒰 := h𝒰, hσ := hσ, hmeas := hmeas, hγ0 := hγ0, h𝔛 := h𝔛', hZ := hZ, hc := hc
      hβ := fun s hs x => by
        simp only [if_pos hs]
        have := (hb s hs).2 x
        exact ⟨by rw [EReal.coe_neg]; exact this.1, this.2⟩ }
  have hβ0 : ∀ s, 0 ≤ (fun s => if 1 ≤ s then bσ s else 0) s := by
    intro s; simp only; split_ifs with h
    · exact (hb s h).1
    · exact le_rfl
  obtain ⟨a1, a2⟩ := final_bd H1 hβ0 T t ht htT
  refine ⟨drm_meas H1 T t ht htT.le, a1, ?_, ?_⟩
  · filter_upwards [a2] with ω h
    refine h.trans (le_of_eq ?_)
    unfold Bd
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    simp [this]
  · intro hn
    have H2 : Hyp Pr (decInfo ℱ 𝒢) σ γ 𝔛 Z c (fun _ => 0) :=
      { h𝒰 := h𝒰, hσ := hσ, hmeas := hmeas, hγ0 := hγ0, h𝔛 := h𝔛', hZ := hZ, hc := hc
        hβ := fun s hs x => by
          have : σ s x (Measure.dirac 0) = 0 := hn s hs x
          simp [this] }
    obtain ⟨-, b2⟩ := final_bd H2 (fun _ => le_rfl) T t ht htT
    filter_upwards [b2] with ω h
    refine h.trans (le_of_eq ?_)
    unfold Bd
    simp
