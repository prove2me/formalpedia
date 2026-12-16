-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_next_chiPosWholeLineRectangle
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:23:26.208385+00:00
-- url     : https://prove2.me/submissions/c60c8166-0fa6-42b3-ad1e-163e6f02c496

import Definitions.hex_c2.hex_d5.Def_Chemotaxis_Paper1_WholeLineChiPosCanonicalRestartNatural
import Definitions.hex_ad.hex_79.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleSqueeze
import Definitions.hex_65.hex_8f.Def_Chemotaxis_Paper1_WholeLineChiPosTargetCeilingNatural
import Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
import Mathlib
import Theorems.hex_4e.hex_ca.Thm_Chemotaxis_Paper1_wholeLine_ge_of_coupled_resolver_reaction_subsolution
import Theorems.hex_de.hex_bd.Thm_Chemotaxis_Paper1_wholeLine_le_of_weighted_resolver_reaction_supersolution

set_option maxSynthPendingDepth 3

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem chiZeroKPPFloor_hasDerivAt (C L lam t : ℝ) :
    HasDerivAt (chiZeroKPPFloor C L lam)
      (lam * (L - chiZeroKPPFloor C L lam t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hexp.const_mul (L - C)).const_sub L using 1 <;> (try rfl)
  simp [chiZeroKPPFloor]; ring
theorem chiZeroKPPFloor_le_target
    {C L lam t : ℝ} (hCL : C ≤ L) :
    chiZeroKPPFloor C L lam t ≤ L := by
  unfold chiZeroKPPFloor
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hCL) (Real.exp_nonneg _))
theorem chiZeroKPPFloor_ge_start
    {C L lam t : ℝ} (hCL : C ≤ L) (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    C ≤ chiZeroKPPFloor C L lam t := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiZeroKPPFloor
  have hgap : 0 ≤ L - C := sub_nonneg.mpr hCL
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiZeroKPPFloor_tendsto_target
    {C L lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiZeroKPPFloor C L lam) atTop (nhds L) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstL : Tendsto (fun _t : ℝ => L) atTop (nhds L) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => L - C) atTop (nhds (L - C)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => L - (L - C) * Real.exp (-lam * t)) atTop (nhds L)
  simpa using hconstL.sub (hconstGap.mul hexp)
end Chemotaxis.Paper1
end
end

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem chiPosTargetCeiling_zero (Ahat D lam : ℝ) :
    chiPosTargetCeiling Ahat D lam 0 = D := by
  simp [chiPosTargetCeiling]
theorem chiPosTargetCeiling_hasDerivAt (Ahat D lam t : ℝ) :
    HasDerivAt (chiPosTargetCeiling Ahat D lam)
      (-lam * (chiPosTargetCeiling Ahat D lam t - Ahat)) t := by
  have hlin : HasDerivAt (fun s : ℝ => -lam * s) (-lam) t := by
    simpa using (hasDerivAt_id t).const_mul (-lam)
  have hexp := hlin.exp
  convert (hasDerivAt_const t Ahat).add (hexp.const_mul (D - Ahat)) using 1 <;> (try rfl)
  simp [chiPosTargetCeiling]; ring
theorem chiPosTargetCeiling_ge_target
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D) :
    Ahat ≤ chiPosTargetCeiling Ahat D lam t := by
  unfold chiPosTargetCeiling
  exact le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hAD) (Real.exp_nonneg _))
theorem chiPosTargetCeiling_le_start
    {Ahat D lam t : ℝ} (hAD : Ahat ≤ D)
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    chiPosTargetCeiling Ahat D lam t ≤ D := by
  have hexp : Real.exp (-lam * t) ≤ 1 := by
    simpa using Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hlam ht))
  unfold chiPosTargetCeiling
  have hgap : 0 ≤ D - Ahat := sub_nonneg.mpr hAD
  nlinarith [mul_le_mul_of_nonneg_left hexp hgap]
theorem chiPosTargetCeiling_tendsto_target
    {Ahat D lam : ℝ} (hlam : 0 < lam) :
    Tendsto (chiPosTargetCeiling Ahat D lam) atTop (nhds Ahat) := by
  have hlin : Tendsto (fun t : ℝ => -lam * t) atTop atBot := by
    have hmul : Tendsto (fun t : ℝ => lam * t) atTop atTop :=
      tendsto_id.const_mul_atTop hlam
    have hsimpa := tendsto_neg_atTop_atBot.comp hmul
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hexp : Tendsto (fun t : ℝ => Real.exp (-lam * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hconstA : Tendsto (fun _t : ℝ => Ahat) atTop (nhds Ahat) :=
    tendsto_const_nhds
  have hconstGap : Tendsto (fun _t : ℝ => D - Ahat) atTop (nhds (D - Ahat)) :=
    tendsto_const_nhds
  change Tendsto
    (fun t : ℝ => Ahat + (D - Ahat) * Real.exp (-lam * t)) atTop (nhds Ahat)
  simpa using hconstA.add (hconstGap.mul hexp)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set Function
open scoped BoundedContinuousFunction Interval NNReal
noncomputable section
namespace Chemotaxis.Paper1
/-- Mirror of `Psi_le_const_general_of_nonneg_le`: a continuous input pinched
in `[c, M]` has resolvent bounded below by `(μ/l)·c`. -/
theorem Psi_ge_const_general_of_nonneg_le
    {u : ℝ → ℝ} {l mu c M : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hu_cont : Continuous u)
    (huM : ∀ y, u y ≤ M)
    (hcu : ∀ y, c ≤ u y) (x : ℝ) :
    (mu / l) * c ≤ Psi u l mu x := by
  have hu_nonneg : ∀ y, 0 ≤ u y := fun y => hc.trans (hcu y)
  have hiu :
      MeasureTheory.Integrable
        (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y) :=
    psi_kernel_mul_bounded_integrable hl hM
      (fun y => by
        rw [abs_of_nonneg (hu_nonneg y)]
        exact huM y)
      x hu_cont.aestronglyMeasurable
  have hic :
      MeasureTheory.Integrable
        (fun y =>
          Real.exp (-Real.sqrt l * |x - y|) * (fun _ : ℝ => c) y) :=
    psi_kernel_mul_bounded_integrable hl hc
      (fun _ => by simp [abs_of_nonneg hc])
      x aestronglyMeasurable_const
  calc
    (mu / l) * c = Psi (fun _ : ℝ => c) l mu x :=
      (Psi_const_general hl x).symm
    _ ≤ Psi u l mu x := Psi_mono hl hmu (fun y => hcu y) x hic hiu
/-- Mirror of `frozenElliptic_le_of_rpow_le`: if the `γ`-power of a bounded
continuous nonnegative input is bounded below by `c ≥ 0`, so is the frozen
elliptic resolver. -/
theorem frozenElliptic_ge_of_rpow_ge
    (p : CMParams) {u : ℝ → ℝ} {c M : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hu_cont : Continuous u)
    (_hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_rpow_le : ∀ x, (u x) ^ p.γ ≤ M)
    (hu_rpow_ge : ∀ x, c ≤ (u x) ^ p.γ) (x : ℝ) :
    c ≤ frozenElliptic p u x := by
  unfold frozenElliptic
  have hγ : 0 ≤ p.γ := by linarith [p.hγ]
  have h := Psi_ge_const_general_of_nonneg_le one_pos one_pos hM hc
    (hu_cont.rpow_const (fun _ => Or.inr hγ))
    hu_rpow_le hu_rpow_ge x
  simpa using h
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem chiPosFloorGap_critical
    {p : CMParams} {M x : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hx : 0 < x) :
    chiPosFloorGap p M x =
      1 - (1 - p.χ) * x ^ p.α - p.χ * M ^ p.γ * x ^ (p.m - 1) := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ = x ^ p.α := by
    rw [← Real.rpow_add hx]
    congr 1
    linarith
  unfold chiPosFloorGap
  rw [mul_sub]
  rw [hpow]
  ring
theorem chiPosCeilingGap_critical
    {p : CMParams} {ell x : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hx : 0 < x) :
    chiPosCeilingGap p ell x =
      (1 - p.χ) * x ^ p.α + p.χ * ell ^ p.γ * x ^ (p.m - 1) - 1 := by
  have hpow : x ^ (p.m - 1) * x ^ p.γ = x ^ p.α := by
    rw [← Real.rpow_add hx]
    congr 1
    linarith
  unfold chiPosCeilingGap
  rw [mul_sub]
  rw [hpow]
  ring
theorem chiPosFloorGap_strictAntiOn_Ioi
    {p : CMParams} {M : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1) (hM : 0 ≤ M) :
    StrictAntiOn (chiPosFloorGap p M) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpowα : x ^ p.α < y ^ p.α :=
    Real.rpow_lt_rpow hx.le hxy hαpos
  have hpowm : x ^ (p.m - 1) ≤ y ^ (p.m - 1) :=
    Real.rpow_le_rpow hx.le hxy.le hm1
  have hlead :
      (1 - p.χ) * x ^ p.α < (1 - p.χ) * y ^ p.α :=
    mul_lt_mul_of_pos_left hpowα (sub_pos.mpr hχ1)
  have htail :
      p.χ * M ^ p.γ * x ^ (p.m - 1) ≤
        p.χ * M ^ p.γ * y ^ (p.m - 1) :=
    mul_le_mul_of_nonneg_left hpowm
      (mul_nonneg hχ0 (Real.rpow_nonneg hM _))
  rw [chiPosFloorGap_critical hcritical hx,
    chiPosFloorGap_critical hcritical hy]
  linarith
theorem chiPosCeilingGap_strictMonoOn_Ioi
    {p : CMParams} {ell : ℝ} (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1) (hell : 0 ≤ ell) :
    StrictMonoOn (chiPosCeilingGap p ell) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpowα : x ^ p.α < y ^ p.α :=
    Real.rpow_lt_rpow hx.le hxy hαpos
  have hpowm : x ^ (p.m - 1) ≤ y ^ (p.m - 1) :=
    Real.rpow_le_rpow hx.le hxy.le hm1
  have hlead :
      (1 - p.χ) * x ^ p.α < (1 - p.χ) * y ^ p.α :=
    mul_lt_mul_of_pos_left hpowα (sub_pos.mpr hχ1)
  have htail :
      p.χ * ell ^ p.γ * x ^ (p.m - 1) ≤
        p.χ * ell ^ p.γ * y ^ (p.m - 1) :=
    mul_le_mul_of_nonneg_left hpowm
      (mul_nonneg hχ0 (Real.rpow_nonneg hell _))
  rw [chiPosCeilingGap_critical hcritical hx,
    chiPosCeilingGap_critical hcritical hy]
  linarith
theorem chiPosFloorGap_continuous (p : CMParams) (M : ℝ) :
    Continuous (chiPosFloorGap p M) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosFloorGap
  exact (continuous_const.sub hα).sub
    (continuous_const.mul (hm.mul (continuous_const.sub hγ)))
theorem chiPosCeilingGap_continuous (p : CMParams) (ell : ℝ) :
    Continuous (chiPosCeilingGap p ell) := by
  have hα : Continuous (fun x : ℝ => x ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hm : Continuous (fun x : ℝ => x ^ (p.m - 1)) :=
    Real.continuous_rpow_const (sub_nonneg.mpr p.hm)
  have hγ : Continuous (fun x : ℝ => x ^ p.γ) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hγ)
  unfold chiPosCeilingGap
  exact (hα.sub continuous_const).sub
    (continuous_const.mul (hm.mul (hγ.sub continuous_const)))
/-- For a continuous strictly decreasing function which crosses zero on an
interval, choose two ordered points on the positive side of the root; the
first residual is at most the prescribed error. -/
theorem exists_two_floor_targets
    {f : ℝ → ℝ} {lo hi δ : ℝ}
    (hlohi : lo < hi) (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (_hanti : StrictAntiOn f (Set.Icc lo hi))
    (hlo : 0 < f lo) (hhi : f hi ≤ 0) :
    ∃ L Lraw, lo < L ∧ L < Lraw ∧ Lraw ≤ hi ∧
      0 < f Lraw ∧ f L ≤ δ := by
  let eta : ℝ := min (f lo / 2) (δ / 2)
  have heta : 0 < eta := lt_min (half_pos hlo) (half_pos hδ)
  have heta_lo : eta < f lo :=
    (min_le_left (f lo / 2) (δ / 2)).trans_lt (half_lt_self hlo)
  have heta_delta : eta ≤ δ := by
    calc eta ≤ δ / 2 := min_le_right _ _
      _ ≤ δ := by linarith
  have heta_mem : eta ∈ Set.Icc (f hi) (f lo) :=
    ⟨hhi.trans heta.le, heta_lo.le⟩
  rcases (intermediate_value_Icc' hlohi.le hcont) heta_mem with
    ⟨L, hLmem, hLval⟩
  have hloL : lo < L := by
    rcases hLmem.1.eq_or_lt with hEq | hlt
    · subst L
      linarith [hLval]
    · exact hlt
  have hcontL : ContinuousOn f (Set.Icc L hi) :=
    hcont.mono (by
      intro x hx
      exact ⟨hLmem.1.trans hx.1, hx.2⟩)
  have heta2_mem : eta / 2 ∈ Set.Icc (f hi) (f L) := by
    rw [hLval]
    exact ⟨hhi.trans (half_pos heta).le, (half_le_self heta.le)⟩
  rcases (intermediate_value_Icc' hLmem.2 hcontL) heta2_mem with
    ⟨Lraw, hLrawmem, hLrawval⟩
  have hLLraw : L < Lraw := by
    rcases hLrawmem.1.eq_or_lt with hEq | hlt
    · subst Lraw
      linarith [hLrawval, hLval]
    · exact hlt
  refine ⟨L, Lraw, hloL, hLLraw, hLrawmem.2, ?_, ?_⟩
  · rw [hLrawval]
    exact half_pos heta
  · rw [hLval]
    exact heta_delta
/-- Increasing counterpart of `exists_two_floor_targets`. -/
theorem exists_two_ceiling_targets
    {f : ℝ → ℝ} {lo hi δ : ℝ}
    (hlohi : lo < hi) (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Icc lo hi))
    (_hmono : StrictMonoOn f (Set.Icc lo hi))
    (hlo : f lo ≤ 0) (hhi : 0 < f hi) :
    ∃ Araw A, lo ≤ Araw ∧ Araw < A ∧ A < hi ∧
      0 < f Araw ∧ f A ≤ δ := by
  let eta : ℝ := min (f hi / 2) (δ / 2)
  have heta : 0 < eta := lt_min (half_pos hhi) (half_pos hδ)
  have heta_hi : eta < f hi :=
    (min_le_left (f hi / 2) (δ / 2)).trans_lt (half_lt_self hhi)
  have heta_delta : eta ≤ δ := by
    calc eta ≤ δ / 2 := min_le_right _ _
      _ ≤ δ := by linarith
  have heta_mem : eta ∈ Set.Icc (f lo) (f hi) :=
    ⟨hlo.trans heta.le, heta_hi.le⟩
  rcases (intermediate_value_Icc hlohi.le hcont) heta_mem with
    ⟨A, hAmem, hAval⟩
  have hAhi : A < hi := by
    rcases hAmem.2.eq_or_lt with hEq | hlt
    · subst A
      linarith [hAval]
    · exact hlt
  have hcontA : ContinuousOn f (Set.Icc lo A) :=
    hcont.mono (by
      intro x hx
      exact ⟨hx.1, hx.2.trans hAmem.2⟩)
  have heta2_mem : eta / 2 ∈ Set.Icc (f lo) (f A) := by
    rw [hAval]
    exact ⟨hlo.trans (half_pos heta).le, half_le_self heta.le⟩
  rcases (intermediate_value_Icc hAmem.1 hcontA) heta2_mem with
    ⟨Araw, hArawmem, hArawval⟩
  have hArawA : Araw < A := by
    rcases hArawmem.2.eq_or_lt with hEq | hlt
    · subst Araw
      linarith [hArawval, hAval]
    · exact hlt
  refine ⟨Araw, A, hArawmem.1, hArawA, hAhi, ?_, ?_⟩
  · rw [hArawval]
    exact half_pos heta
  · rw [hAval]
    exact heta_delta
theorem exists_chiPos_floor_targets
    {p : CMParams} {ell M δ : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 ≤ M)
    (hmargin : 0 < chiPosFloorGap p M ell) (hδ : 0 < δ) :
    ∃ L Lraw, ell < L ∧ L < Lraw ∧ Lraw ≤ 1 ∧
      0 < chiPosFloorGap p M Lraw ∧ chiPosFloorGap p M L ≤ δ := by
  apply exists_two_floor_targets hell1 hδ
      ((chiPosFloorGap_continuous p M).continuousOn)
  · exact (chiPosFloorGap_strictAntiOn_Ioi hcritical hχ0 hχ1
      (zero_le_one.trans h1M)).mono (by
      intro x hx
      exact hell.trans_le hx.1)
  · exact hmargin
  · rw [chiPosFloorGap_critical hcritical zero_lt_one]
    have hMpow : 1 ≤ M ^ p.γ := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one h1M (zero_le_one.trans p.hγ)
    simp only [Real.one_rpow]
    nlinarith
theorem exists_chiPos_ceiling_targets
    {p : CMParams} {ell M δ : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 < M)
    (hmargin : 0 < chiPosCeilingGap p ell M) (hδ : 0 < δ) :
    ∃ Araw A, 1 ≤ Araw ∧ Araw < A ∧ A < M ∧
      0 < chiPosCeilingGap p ell Araw ∧ chiPosCeilingGap p ell A ≤ δ := by
  apply exists_two_ceiling_targets h1M hδ
      ((chiPosCeilingGap_continuous p ell).continuousOn)
  · exact (chiPosCeilingGap_strictMonoOn_Ioi hcritical hχ0 hχ1 hell.le).mono (by
      intro x hx
      exact zero_lt_one.trans_le hx.1)
  · rw [chiPosCeilingGap_critical hcritical zero_lt_one]
    have hellpow : ell ^ p.γ < 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_lt_rpow hell.le hell1 (lt_of_lt_of_le zero_lt_one p.hγ)
    simp only [Real.one_rpow]
    nlinarith
  · exact hmargin
theorem chiPosFloorGap_le_iff_target_inequality
    {p : CMParams} {M L δ : ℝ} :
    chiPosFloorGap p M L ≤ δ ↔
      1 - L ^ p.α ≤
        p.χ * (L ^ (p.m - 1) * (M ^ p.γ - L ^ p.γ)) + δ := by
  unfold chiPosFloorGap
  constructor <;> intro h <;> linarith
theorem chiPosCeilingGap_le_iff_target_inequality
    {p : CMParams} {ell A δ : ℝ} :
    chiPosCeilingGap p ell A ≤ δ ↔
      A ^ p.α - 1 ≤
        p.χ * (A ^ (p.m - 1) * (A ^ p.γ - ell ^ p.γ)) + δ := by
  unfold chiPosCeilingGap
  constructor <;> intro h <;> linarith
/-- Lowering the resolver ceiling can only increase the floor residual. -/
theorem chiPosFloorGap_anti_resolver_ceiling
    {p : CMParams} {x M' M : ℝ}
    (hχ0 : 0 ≤ p.χ) (hx : 0 ≤ x) (hM' : 0 ≤ M') (hM'M : M' ≤ M) :
    chiPosFloorGap p M x ≤ chiPosFloorGap p M' x := by
  have hm1 : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hMpow : M' ^ p.γ ≤ M ^ p.γ :=
    Real.rpow_le_rpow hM' hM'M (zero_le_one.trans p.hγ)
  have hxpow : 0 ≤ x ^ (p.m - 1) := Real.rpow_nonneg hx _
  unfold chiPosFloorGap
  have hprod :
      x ^ (p.m - 1) * (M' ^ p.γ - x ^ p.γ) ≤
        x ^ (p.m - 1) * (M ^ p.γ - x ^ p.γ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hMpow _) hxpow
  nlinarith [mul_le_mul_of_nonneg_left hprod hχ0]
/-- Raising the resolver floor can only increase the ceiling residual. -/
theorem chiPosCeilingGap_mono_resolver_floor
    {p : CMParams} {ell ell' x : ℝ}
    (hχ0 : 0 ≤ p.χ) (hell : 0 ≤ ell) (hellell' : ell ≤ ell')
    (hx : 0 ≤ x) :
    chiPosCeilingGap p ell x ≤ chiPosCeilingGap p ell' x := by
  have hellpow : ell ^ p.γ ≤ ell' ^ p.γ :=
    Real.rpow_le_rpow hell hellell' (zero_le_one.trans p.hγ)
  have hxpow : 0 ≤ x ^ (p.m - 1) := Real.rpow_nonneg hx _
  unfold chiPosCeilingGap
  have hprod :
      x ^ (p.m - 1) * (x ^ p.γ - ell' ^ p.γ) ≤
        x ^ (p.m - 1) * (x ^ p.γ - ell ^ p.γ) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hellpow _) hxpow
  nlinarith [mul_le_mul_of_nonneg_left hprod hχ0]
/-- Coupled target selection for a full rectangle round.  The old endpoint
strict margins propagate to strict margins for the new rectangle `[L,A]`. -/
theorem exists_chiPos_rectangle_round_targets
    {p : CMParams} {ell M δ : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (hell1 : ell < 1) (h1M : 1 < M)
    (hfloorMargin : 0 < chiPosFloorGap p M ell)
    (hceilingMargin : 0 < chiPosCeilingGap p ell M)
    (hδ : 0 < δ) :
    Nonempty (ChiPosRectangleRoundTargets p ell M δ) := by
  rcases exists_chiPos_floor_targets hcritical hχ0 hχ1 hell hell1 h1M.le
      hfloorMargin hδ with
    ⟨L, Lraw, hellL, hLLraw, hLraw1, hfloorRaw, hfloorδgap⟩
  have hceilMarginL : 0 < chiPosCeilingGap p L M :=
    hceilingMargin.trans_le
      (chiPosCeilingGap_mono_resolver_floor hχ0 hell.le hellL.le
        (zero_le_one.trans h1M.le))
  rcases exists_chiPos_ceiling_targets hcritical hχ0 hχ1
      (hell.trans hellL) (hLLraw.trans_le hLraw1) h1M
      hceilMarginL hδ with
    ⟨Araw, A, h1Araw, hArawA, hAM, hceilRaw, hceilδgap⟩
  have hfloorAtL : 0 < chiPosFloorGap p M L := by
    have hLpos : L ∈ Set.Ioi (0 : ℝ) := hell.trans hellL
    have hLrawpos : Lraw ∈ Set.Ioi (0 : ℝ) := hLpos.trans hLLraw
    exact hfloorRaw.trans
      (chiPosFloorGap_strictAntiOn_Ioi hcritical hχ0 hχ1
        (zero_le_one.trans h1M.le)
        hLpos hLrawpos hLLraw)
  have hA0 : 0 ≤ A := zero_le_one.trans (h1Araw.trans hArawA.le)
  have hnextFloor : 0 < chiPosFloorGap p A L :=
    hfloorAtL.trans_le
      (chiPosFloorGap_anti_resolver_ceiling hχ0 (hell.trans hellL).le
        hA0 hAM.le)
  have hnextCeil : 0 < chiPosCeilingGap p L A := by
    have hArawpos : Araw ∈ Set.Ioi (0 : ℝ) := zero_lt_one.trans_le h1Araw
    have hApos : A ∈ Set.Ioi (0 : ℝ) := hArawpos.trans hArawA
    exact hceilRaw.trans
      (chiPosCeilingGap_strictMonoOn_Ioi hcritical hχ0 hχ1
        (hell.trans hellL).le
        hArawpos hApos hArawA)
  exact ⟨
    { L := L
      Lraw := Lraw
      Araw := Araw
      A := A
      ell_lt_L := hellL
      L_lt_Lraw := hLLraw
      Lraw_le_one := hLraw1
      one_le_Araw := h1Araw
      Araw_lt_A := hArawA
      A_lt_M := hAM
      floor_raw_margin := hfloorRaw
      floor_delta :=
        chiPosFloorGap_le_iff_target_inequality.mp hfloorδgap
      ceiling_raw_margin := hceilRaw
      ceiling_delta :=
        chiPosCeilingGap_le_iff_target_inequality.mp hceilδgap
      next_floor_margin := hnextFloor
      next_ceiling_margin := hnextCeil }⟩
theorem chiPosRectangleFloorRate_pos
    {p : CMParams} {M C L : ℝ}
    (hC : 0 < C) (hCL : C < L) (hgap : 0 < chiPosFloorGap p M L) :
    0 < chiPosRectangleFloorRate p M C L := by
  unfold chiPosRectangleFloorRate
  exact div_pos (mul_pos hC hgap) (by linarith)
theorem chiPosRectangleFloorRate_mul_gap_le
    {p : CMParams} {M C L : ℝ}
    (hC : 0 < C) (hCL : C < L) (hgap : 0 < chiPosFloorGap p M L) :
    chiPosRectangleFloorRate p M C L * (L - C) ≤
      C * chiPosFloorGap p M L := by
  have hden : 0 < L - C + 1 := by linarith
  have hfrac : (L - C) / (L - C + 1) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  unfold chiPosRectangleFloorRate
  calc
    (C * chiPosFloorGap p M L / (L - C + 1)) * (L - C) =
        (C * chiPosFloorGap p M L) * ((L - C) / (L - C + 1)) := by ring
    _ ≤ (C * chiPosFloorGap p M L) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_pos hC hgap).le
    _ = C * chiPosFloorGap p M L := mul_one _
/-- The target-capped floor is a subsolution after retaining the weighted
resolver-ceiling defect `χ b^m (M^γ-b^γ)`. -/
theorem chiZeroKPPFloor_weighted_subsolution
    {p : CMParams} {M C L t : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hC : 0 < C) (hCL : C < L) (hL1 : L ≤ 1) (h1M : 1 ≤ M)
    (hgap : 0 < chiPosFloorGap p M L) (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L)) t +
        p.χ * (chiZeroKPPFloor C L
          (chiPosRectangleFloorRate p M C L) t) ^ p.m *
          (M ^ p.γ - (chiZeroKPPFloor C L
            (chiPosRectangleFloorRate p M C L) t) ^ p.γ) ≤
      reactionFun p.α
        (chiZeroKPPFloor C L (chiPosRectangleFloorRate p M C L) t) := by
  have _ := hL1
  let lam : ℝ := chiPosRectangleFloorRate p M C L
  let B : ℝ := chiZeroKPPFloor C L lam t
  have hlam : 0 < lam := chiPosRectangleFloorRate_pos hC hCL hgap
  have hBderiv : deriv (chiZeroKPPFloor C L lam) t = lam * (L - B) := by
    simpa [B] using (chiZeroKPPFloor_hasDerivAt C L lam t).deriv
  have hBge : C ≤ B := chiZeroKPPFloor_ge_start hCL.le hlam.le ht
  have hBle : B ≤ L := chiZeroKPPFloor_le_target hCL.le
  have hBpos : 0 < B := hC.trans_le hBge
  have hBmem : B ∈ Set.Ioi (0 : ℝ) := hBpos
  have hLmem : L ∈ Set.Ioi (0 : ℝ) := hC.trans hCL
  have hgapMono : chiPosFloorGap p M L ≤ chiPosFloorGap p M B := by
    by_cases hEq : B = L
    · simp [hEq]
    · exact (chiPosFloorGap_strictAntiOn_Ioi hcritical hχ0 hχ1
        (zero_le_one.trans h1M)
        hBmem hLmem (lt_of_le_of_ne hBle hEq)).le
  have htime : lam * (L - B) ≤ lam * (L - C) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hBge L) hlam.le
  have hbudget : lam * (L - C) ≤ C * chiPosFloorGap p M L := by
    simpa [lam] using chiPosRectangleFloorRate_mul_gap_le hC hCL hgap
  have hprod :
      C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M B := by
    calc
      C * chiPosFloorGap p M L ≤ B * chiPosFloorGap p M L :=
        mul_le_mul_of_nonneg_right hBge hgap.le
      _ ≤ B * chiPosFloorGap p M B :=
        mul_le_mul_of_nonneg_left hgapMono hBpos.le
  have hweighted :
      B * chiPosFloorGap p M B =
        reactionFun p.α B - p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by
    have hm : B * B ^ (p.m - 1) = B ^ p.m :=
      mul_rpow_sub_one p.m p.hm hBpos.le
    unfold chiPosFloorGap reactionFun
    calc
      B * (1 - B ^ p.α -
          p.χ * (B ^ (p.m - 1) * (M ^ p.γ - B ^ p.γ))) =
          B * (1 - B ^ p.α) -
            p.χ * (B * B ^ (p.m - 1)) * (M ^ p.γ - B ^ p.γ) := by ring
      _ = B * (1 - B ^ p.α) -
          p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) := by rw [hm]
  change deriv (chiZeroKPPFloor C L lam) t +
      p.χ * B ^ p.m * (M ^ p.γ - B ^ p.γ) ≤ reactionFun p.α B
  rw [hBderiv]
  linarith [htime, hbudget, hprod, hweighted]
theorem chiPosRectangleCeilingRate_pos
    {p : CMParams} {ell A D : ℝ}
    (hA : 0 < A) (hAD : A < D) (hgap : 0 < chiPosCeilingGap p ell A) :
    0 < chiPosRectangleCeilingRate p ell A D := by
  unfold chiPosRectangleCeilingRate
  exact div_pos (mul_pos hA hgap) (by linarith)
theorem chiPosRectangleCeilingRate_mul_gap_le
    {p : CMParams} {ell A D : ℝ}
    (hA : 0 < A) (hAD : A < D) (hgap : 0 < chiPosCeilingGap p ell A) :
    chiPosRectangleCeilingRate p ell A D * (D - A) ≤
      A * chiPosCeilingGap p ell A := by
  have hden : 0 < D - A + 1 := by linarith
  have hfrac : (D - A) / (D - A + 1) ≤ 1 :=
    (div_le_one hden).2 (by linarith)
  unfold chiPosRectangleCeilingRate
  calc
    (A * chiPosCeilingGap p ell A / (D - A + 1)) * (D - A) =
        (A * chiPosCeilingGap p ell A) * ((D - A) / (D - A + 1)) := by ring
    _ ≤ (A * chiPosCeilingGap p ell A) * 1 :=
      mul_le_mul_of_nonneg_left hfrac (mul_pos hA hgap).le
    _ = A * chiPosCeilingGap p ell A := mul_one _
/-- The target-capped ceiling is a supersolution after retaining the weighted
resolver-floor contribution `χ a^m (a^γ-ell^γ)`. -/
theorem chiPosTargetCeiling_weighted_supersolution
    {p : CMParams} {ell A D t : ℝ}
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (hell1 : ell ≤ 1) (h1A : 1 ≤ A) (hAD : A < D)
    (hgap : 0 < chiPosCeilingGap p ell A) (ht : 0 ≤ t) :
    reactionFun p.α
        (chiPosTargetCeiling A D (chiPosRectangleCeilingRate p ell A D) t) +
        p.χ * (chiPosTargetCeiling A D
          (chiPosRectangleCeilingRate p ell A D) t) ^ p.m *
          ((chiPosTargetCeiling A D
            (chiPosRectangleCeilingRate p ell A D) t) ^ p.γ - ell ^ p.γ) ≤
      deriv (chiPosTargetCeiling A D
        (chiPosRectangleCeilingRate p ell A D)) t := by
  have _ := hell1
  let lam : ℝ := chiPosRectangleCeilingRate p ell A D
  let B : ℝ := chiPosTargetCeiling A D lam t
  have hApos : 0 < A := zero_lt_one.trans_le h1A
  have hlam : 0 < lam := chiPosRectangleCeilingRate_pos hApos hAD hgap
  have hBderiv : deriv (chiPosTargetCeiling A D lam) t = -lam * (B - A) := by
    simpa [B] using (chiPosTargetCeiling_hasDerivAt A D lam t).deriv
  have hBge : A ≤ B := chiPosTargetCeiling_ge_target hAD.le
  have hBle : B ≤ D := chiPosTargetCeiling_le_start hAD.le hlam.le ht
  have hBpos : 0 < B := hApos.trans_le hBge
  have hAmem : A ∈ Set.Ioi (0 : ℝ) := hApos
  have hBmem : B ∈ Set.Ioi (0 : ℝ) := hBpos
  have hgapMono : chiPosCeilingGap p ell A ≤ chiPosCeilingGap p ell B := by
    by_cases hEq : A = B
    · simp [hEq]
    · exact (chiPosCeilingGap_strictMonoOn_Ioi hcritical hχ0 hχ1 hell.le
        hAmem hBmem (lt_of_le_of_ne hBge hEq)).le
  have htime : lam * (B - A) ≤ lam * (D - A) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hBle A) hlam.le
  have hbudget : lam * (D - A) ≤ A * chiPosCeilingGap p ell A := by
    simpa [lam] using chiPosRectangleCeilingRate_mul_gap_le hApos hAD hgap
  have hprod :
      A * chiPosCeilingGap p ell A ≤ B * chiPosCeilingGap p ell B := by
    calc
      A * chiPosCeilingGap p ell A ≤ B * chiPosCeilingGap p ell A :=
        mul_le_mul_of_nonneg_right hBge hgap.le
      _ ≤ B * chiPosCeilingGap p ell B :=
        mul_le_mul_of_nonneg_left hgapMono hBpos.le
  have hweighted :
      reactionFun p.α B + p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) =
        -(B * chiPosCeilingGap p ell B) := by
    have hm : B * B ^ (p.m - 1) = B ^ p.m :=
      mul_rpow_sub_one p.m p.hm hBpos.le
    have hgapExpand :
        B * chiPosCeilingGap p ell B =
          B * (B ^ p.α - 1) -
            p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) := by
      unfold chiPosCeilingGap
      calc
        B * (B ^ p.α - 1 -
            p.χ * (B ^ (p.m - 1) * (B ^ p.γ - ell ^ p.γ))) =
            B * (B ^ p.α - 1) -
              p.χ * (B * B ^ (p.m - 1)) *
                (B ^ p.γ - ell ^ p.γ) := by ring
        _ = B * (B ^ p.α - 1) -
            p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) := by rw [hm]
    rw [hgapExpand]
    unfold reactionFun
    ring
  change reactionFun p.α B + p.χ * B ^ p.m * (B ^ p.γ - ell ^ p.γ) ≤
      deriv (chiPosTargetCeiling A D lam) t
  rw [hBderiv, hweighted]
  linarith [htime, hbudget, hprod]
/-- The floor raw target packaged by a rectangle round carries its weighted
ODE budget, starting from the old floor `ell`. -/
theorem ChiPosRectangleRoundTargets.floor_weighted_subsolution
    {p : CMParams} {ell M δ t : ℝ}
    (r : ChiPosRectangleRoundTargets p ell M δ)
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (h1M : 1 ≤ M) (ht : 0 ≤ t) :
    deriv (chiZeroKPPFloor ell r.Lraw
      (chiPosRectangleFloorRate p M ell r.Lraw)) t +
        p.χ * (chiZeroKPPFloor ell r.Lraw
          (chiPosRectangleFloorRate p M ell r.Lraw) t) ^ p.m *
          (M ^ p.γ - (chiZeroKPPFloor ell r.Lraw
            (chiPosRectangleFloorRate p M ell r.Lraw) t) ^ p.γ) ≤
      reactionFun p.α
        (chiZeroKPPFloor ell r.Lraw
          (chiPosRectangleFloorRate p M ell r.Lraw) t) := by
  exact chiZeroKPPFloor_weighted_subsolution hcritical hχ0 hχ1 hell
    (r.ell_lt_L.trans r.L_lt_Lraw) r.Lraw_le_one h1M
    r.floor_raw_margin ht
/-- The ceiling raw target packaged by a rectangle round carries its weighted
ODE budget, starting from the old ceiling `M` and using the new floor `L`. -/
theorem ChiPosRectangleRoundTargets.ceiling_weighted_supersolution
    {p : CMParams} {ell M δ t : ℝ}
    (r : ChiPosRectangleRoundTargets p ell M δ)
    (hcritical : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχ1 : p.χ < 1)
    (hell : 0 < ell) (ht : 0 ≤ t) :
    reactionFun p.α
        (chiPosTargetCeiling r.Araw M
          (chiPosRectangleCeilingRate p r.L r.Araw M) t) +
        p.χ * (chiPosTargetCeiling r.Araw M
          (chiPosRectangleCeilingRate p r.L r.Araw M) t) ^ p.m *
          ((chiPosTargetCeiling r.Araw M
            (chiPosRectangleCeilingRate p r.L r.Araw M) t) ^ p.γ -
              r.L ^ p.γ) ≤
      deriv (chiPosTargetCeiling r.Araw M
        (chiPosRectangleCeilingRate p r.L r.Araw M)) t := by
  exact chiPosTargetCeiling_weighted_supersolution hcritical hχ0 hχ1
    (hell.trans r.ell_lt_L)
    (r.L_lt_Lraw.le.trans r.Lraw_le_one) r.one_le_Araw
    (r.Araw_lt_A.trans r.A_lt_M) r.ceiling_raw_margin ht
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Algebraic fixed-point expansion of the paper wave operator at a positive
population value.  This is the exact nondivergence form consumed by the
buffered half-line comparison. -/
theorem paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos
    (p : CMParams) {c : ℝ} {q : ℝ → ℝ} {x : ℝ}
    (hqx : 0 < q x) :
    paperWaveOperator p c q q x =
      iteratedDeriv 2 q x + c * deriv q x -
        p.χ *
          (p.m * (q x) ^ (p.m - 1) * deriv q x *
              deriv (frozenElliptic p q) x +
            (q x) ^ p.m *
              (frozenElliptic p q x - (q x) ^ p.γ)) +
        reactionFun p.α (q x) := by
  have hpow_m : (q x) ^ p.m = q x * (q x) ^ (p.m - 1) := by
    calc
      (q x) ^ p.m = (q x) ^ (1 + (p.m - 1)) := by congr 1; ring
      _ = (q x) ^ (1 : ℝ) * (q x) ^ (p.m - 1) := by
        rw [Real.rpow_add hqx]
      _ = q x * (q x) ^ (p.m - 1) := by rw [Real.rpow_one]
  have hpow_tail :
      q x * (q x) ^ (p.m + p.γ - 1) =
        (q x) ^ p.m * (q x) ^ p.γ := by
    calc
      q x * (q x) ^ (p.m + p.γ - 1) =
          (q x) ^ (1 : ℝ) * (q x) ^ (p.m + p.γ - 1) := by
            rw [Real.rpow_one]
      _ = (q x) ^ ((1 : ℝ) + (p.m + p.γ - 1)) := by
            rw [← Real.rpow_add hqx]
      _ = (q x) ^ (p.m + p.γ) := by congr 1; ring
      _ = (q x) ^ p.m * (q x) ^ p.γ := by
            rw [Real.rpow_add hqx]
  unfold paperWaveOperator reactionFun
  dsimp only
  linear_combination
    p.χ * frozenElliptic p q x * hpow_m + p.χ * hpow_tail
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The time derivative of packaged restart data, stated using `deriv`. -/
theorem WholeLineChiPosCanonicalRestartData.time_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => d.q r x)
      (deriv (fun r : ℝ => d.q r x) s) s :=
  (d.time_operator hs).differentiableAt.hasDerivAt
/-- First spatial differentiability of every positive restart slice. -/
theorem WholeLineChiPosCanonicalRestartData.space_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => d.q s y)
      (deriv (fun y : ℝ => d.q s y) x) x :=
  ((d.slice_contDiff_two hs).differentiable (by norm_num)).differentiableAt.hasDerivAt
/-- Second spatial differentiability of every positive restart slice. -/
theorem WholeLineChiPosCanonicalRestartData.space_deriv_hasDerivAt
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y)
      (deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x) x :=
  (d.slice_contDiff_two hs).differentiable_deriv_two.differentiableAt.hasDerivAt
/-- Expanded nondivergence-form PDE satisfied by packaged restart data. -/
theorem WholeLineChiPosCanonicalRestartData.expanded_pde
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    {s x : ℝ} (hs : 0 < s) :
    deriv (fun r : ℝ => d.q r x) s =
      deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x +
        (0 : ℝ) * deriv (fun y : ℝ => d.q s y) x -
        p.χ *
          (p.m * (d.q s x) ^ (p.m - 1) *
              deriv (fun y : ℝ => d.q s y) x *
              deriv (frozenElliptic p (d.q s)) x +
            (d.q s x) ^ p.m *
              (frozenElliptic p (d.q s) x - (d.q s x) ^ p.γ)) +
        reactionFun p.α (d.q s x) := by
  have hiter : iteratedDeriv 2 (d.q s) x =
      deriv (fun y : ℝ => deriv (fun z : ℝ => d.q s z) y) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  calc
    deriv (fun r : ℝ => d.q r x) s =
        paperWaveOperator p 0 (d.q s) (d.q s) x := (d.time_operator hs).deriv
    _ = iteratedDeriv 2 (d.q s) x +
          (0 : ℝ) * deriv (d.q s) x -
          p.χ *
            (p.m * (d.q s x) ^ (p.m - 1) * deriv (d.q s) x *
                deriv (frozenElliptic p (d.q s)) x +
              (d.q s x) ^ p.m *
                (frozenElliptic p (d.q s) x - (d.q s x) ^ p.γ)) +
          reactionFun p.α (d.q s x) :=
      paperWaveOperator_fixedPoint_eq_bufferedForm_of_pos p (d.positive hs)
    _ = _ := by rw [hiter]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real Function
noncomputable section
namespace Chemotaxis.Paper1
/-- An eventual population ceiling gives the corresponding frozen resolver
ceiling on every positive restarted slice. -/
theorem WholeLineChiPosCanonicalRestartData.frozenElliptic_le_of_le
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G M : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hM : 0 ≤ M)
    (hqM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x, d.q s x ≤ M)
    {s x : ℝ} (hs : 0 < s) :
    frozenElliptic p (d.q s) x ≤ M ^ p.γ := by
  apply frozenElliptic_le_of_rpow_le p
    (Real.rpow_nonneg hM p.γ)
    ((d.slice_contDiff_two hs).continuous)
    (fun y => (d.mem_Icc hs.le y).1)
  intro y
  exact Real.rpow_le_rpow (d.mem_Icc hs.le y).1 (hqM hs.le y)
    (zero_le_one.trans p.hγ)
/-- An eventual population floor gives the corresponding frozen resolver
floor on every positive restarted slice. -/
theorem WholeLineChiPosCanonicalRestartData.frozenElliptic_ge_of_ge
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G ell : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hG : 0 ≤ G) (hell : 0 ≤ ell)
    (hqell : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x, ell ≤ d.q s x)
    {s x : ℝ} (hs : 0 < s) :
    ell ^ p.γ ≤ frozenElliptic p (d.q s) x := by
  apply frozenElliptic_ge_of_rpow_ge p
    (M := G ^ p.γ) (c := ell ^ p.γ)
    (Real.rpow_nonneg hG p.γ) (Real.rpow_nonneg hell p.γ)
    ((d.slice_contDiff_two hs).continuous)
    (fun y => (d.mem_Icc hs.le y).1)
  · intro y
    exact Real.rpow_le_rpow (d.mem_Icc hs.le y).1
      (d.mem_Icc hs.le y).2 (zero_le_one.trans p.hγ)
  · intro y
    exact Real.rpow_le_rpow hell (hqell hs.le y)
      (zero_le_one.trans p.hγ)
/-- Forward-time wrapper around the coupled whole-line floor comparison. -/
theorem WholeLineChiPosCanonicalRestartData.ge_of_coupled_subsolution
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G Dup : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hchi : 0 < p.χ) (hG : 0 ≤ G) {b : ℝ → ℝ}
    (hcontb : Continuous b)
    (hbrange : ∀ s, 0 ≤ s → b s ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, b 0 ≤ d.q 0 x)
    (htimeb : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt b (deriv b s) s)
    (hresolver : ∀ ⦃s x : ℝ⦄, 0 < s →
      frozenElliptic p (d.q s) x ≤ Dup)
    (hpdeb : ∀ ⦃s : ℝ⦄, 0 < s →
      deriv b s + p.χ * (b s) ^ p.m * (Dup - (b s) ^ p.γ) ≤
        reactionFun p.α (b s)) :
    ∀ s, 0 ≤ s → ∀ x, b s ≤ d.q s x := by
  intro s hs x
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := wholeLine_ge_of_coupled_resolver_reaction_subsolution
    p hchi hT hG d.continuous hcontb
    (fun t ht y => d.mem_Icc ht.1 y)
    (fun t ht => hbrange t ht.1)
    hinit
    (fun _t _y ht => d.time_hasDerivAt ht.1)
    (fun _t _y ht => d.space_hasDerivAt ht.1)
    (fun _t _y ht => d.space_deriv_hasDerivAt ht.1)
    (fun _t ht => htimeb ht.1)
    (fun _t _y ht => by simpa using d.expanded_pde ht.1)
    (fun _t _y ht => hresolver ht.1)
    (fun _t ht => hpdeb ht.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x
/-- Forward-time wrapper around the coupled whole-line ceiling comparison. -/
theorem WholeLineChiPosCanonicalRestartData.le_of_weighted_supersolution
    {p : CMParams} {u₀ : WholeLineBUC} {t₀ G Dlo : ℝ}
    (d : WholeLineChiPosCanonicalRestartData p u₀ t₀ G)
    (hchi : 0 < p.χ) (hG : 0 ≤ G) {a : ℝ → ℝ}
    (hconta : Continuous a)
    (harange : ∀ s, 0 ≤ s → a s ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, d.q 0 x ≤ a 0)
    (htimea : ∀ ⦃s : ℝ⦄, 0 < s → HasDerivAt a (deriv a s) s)
    (hresolver : ∀ ⦃s x : ℝ⦄, 0 < s →
      Dlo ≤ frozenElliptic p (d.q s) x)
    (hpdea : ∀ ⦃s : ℝ⦄, 0 < s →
      reactionFun p.α (a s) +
          p.χ * (a s) ^ p.m * ((a s) ^ p.γ - Dlo) ≤ deriv a s) :
    ∀ s, 0 ≤ s → ∀ x, d.q s x ≤ a s := by
  intro s hs x
  let T : ℝ := s + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hcomp := wholeLine_le_of_weighted_resolver_reaction_supersolution
    p hchi hT hG d.continuous hconta
    (fun t ht y => d.mem_Icc ht.1 y)
    (fun t ht => harange t ht.1)
    hinit
    (fun _t _y ht => d.time_hasDerivAt ht.1)
    (fun _t _y ht => d.space_hasDerivAt ht.1)
    (fun _t _y ht => d.space_deriv_hasDerivAt ht.1)
    (fun _t ht => htimea ht.1)
    (fun _t _y ht => by simpa using d.expanded_pde ht.1)
    (fun _t _y ht => hresolver ht.1)
    (fun _t ht => hpdea ht.1)
  exact hcomp s ⟨hs, by dsimp [T]; linarith⟩ x
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Topology Set Real Function
open Chemotaxis

theorem solution
    (p : CMParams) (hchi : 0 < p.χ) (hchi_lt : p.χ < 1)
    (hcritical : p.α = p.m + p.γ - 1)
    (hregime : WholeLineCauchyCeilingRegime p)
    (u₀ : WholeLineBUC) (hu₀ : ∀ x, 0 ≤ u₀.1 x)
    (hleft : StrictlyPositiveAtLeft u₀.1)
    {G δ : ℝ} (hG : 0 ≤ G)
    (hglobal : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ G)
    (hδ : 0 < δ)
    (old : ChiPosWholeLineRectangle p (wholeLineCauchyGlobalU p u₀)) :
    Nonempty {new : ChiPosWholeLineRectangle p
        (wholeLineCauchyGlobalU p u₀) //
      ChiPosWholeLineRectangleStep p δ old new} := by
  obtain ⟨targets⟩ := exists_chiPos_rectangle_round_targets
    hcritical hchi.le hchi_lt old.ell_pos old.ell_lt_one old.one_lt_M
      old.floor_margin old.ceiling_margin hδ
  let H : ℝ := max G old.M
  have hH : 0 ≤ H := hG.trans (le_max_left G old.M)
  have hMH : old.M ≤ H := le_max_right G old.M
  have hglobalH : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x,
      wholeLineCauchyGlobalU p u₀ t x ≤ H := by
    intro t ht x
    exact (hglobal ht x).trans (le_max_left G old.M)
  let t₀ : ℝ := max old.start 1
  have ht₀ : 0 < t₀ :=
    zero_lt_one.trans_le (le_max_right old.start 1)
  have hold_t₀ : old.start ≤ t₀ := le_max_left old.start 1
  let floorData := wholeLineCauchyGlobal_positiveRestartData
    p hregime u₀ hu₀ hleft ht₀ hglobalH
  have hfloorDataM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
      floorData.q s x ≤ old.M := by
    intro s hs x
    rw [floorData.eq_global hs x]
    exact (old.bounds (t₀ + s) (by
      exact hold_t₀.trans (le_add_of_nonneg_right hs)) x).2
  let floorRate : ℝ :=
    chiPosRectangleFloorRate p old.M old.ell targets.Lraw
  let floorBarrier : ℝ → ℝ :=
    chiZeroKPPFloor old.ell targets.Lraw floorRate
  have hfloorRate : 0 < floorRate := by
    exact chiPosRectangleFloorRate_pos old.ell_pos
      (targets.ell_lt_L.trans targets.L_lt_Lraw)
      targets.floor_raw_margin
  have hfloorInit : ∀ x, floorBarrier 0 ≤ floorData.q 0 x := by
    intro x
    rw [show floorBarrier 0 = old.ell by simp [floorBarrier]]
    rw [floorData.eq_global (s := 0) le_rfl x]
    simpa using (old.bounds t₀ hold_t₀ x).1
  have hfloorRange : ∀ s, 0 ≤ s →
      floorBarrier s ∈ Set.Icc (0 : ℝ) H := by
    intro s hs
    have hge : old.ell ≤ floorBarrier s := by
      exact chiZeroKPPFloor_ge_start
        (targets.ell_lt_L.trans targets.L_lt_Lraw).le hfloorRate.le hs
    have hle : floorBarrier s ≤ targets.Lraw := by
      exact chiZeroKPPFloor_le_target
        (targets.ell_lt_L.trans targets.L_lt_Lraw).le
    exact ⟨old.ell_pos.le.trans hge,
      hle.trans (targets.Lraw_le_one.trans
        (old.one_lt_M.le.trans hMH))⟩
  have hfloorAll : ∀ s, 0 ≤ s → ∀ x,
      floorBarrier s ≤ floorData.q s x := by
    apply floorData.ge_of_coupled_subsolution hchi hH
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiZeroKPPFloor_hasDerivAt
        old.ell targets.Lraw floorRate s).continuousAt
    · exact hfloorRange
    · exact hfloorInit
    · intro s hs
      exact (chiZeroKPPFloor_hasDerivAt
        old.ell targets.Lraw floorRate s).differentiableAt.hasDerivAt
    · intro s x hs
      exact floorData.frozenElliptic_le_of_le
        (M := old.M) (s := s) (x := x)
        (zero_le_one.trans old.one_lt_M.le) hfloorDataM hs
    · intro s hs
      exact targets.floor_weighted_subsolution hcritical hchi.le hchi_lt
        old.ell_pos old.one_lt_M.le hs.le
  have hfloorTend : Tendsto floorBarrier atTop (nhds targets.Lraw) := by
    exact chiZeroKPPFloor_tendsto_target hfloorRate
  have hfloorNhd : Set.Ioi targets.L ∈ nhds targets.Lraw :=
    Ioi_mem_nhds targets.L_lt_Lraw
  obtain ⟨Sfloor, hSfloor⟩ := eventually_atTop.1
    (hfloorTend.eventually hfloorNhd)
  let sfloor : ℝ := max Sfloor 0
  have hsfloor : 0 ≤ sfloor := le_max_right Sfloor 0
  have hS_sfloor : Sfloor ≤ sfloor := le_max_left Sfloor 0
  let t₁ : ℝ := t₀ + sfloor
  have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith
  let ceilingData := wholeLineCauchyGlobal_positiveRestartData
    p hregime u₀ hu₀ hleft ht₁ hglobalH
  have hceilingDataM : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
      ceilingData.q s x ≤ old.M := by
    intro s hs x
    rw [ceilingData.eq_global hs x]
    exact (old.bounds (t₁ + s) (by
      have : old.start ≤ t₁ := by
        dsimp [t₁]
        exact hold_t₀.trans (le_add_of_nonneg_right hsfloor)
      exact this.trans (le_add_of_nonneg_right hs)) x).2
  have hceilingDataL : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ x,
      targets.L ≤ ceilingData.q s x := by
    intro s hs x
    have helapsed : 0 ≤ sfloor + s := add_nonneg hsfloor hs
    have hbarrier : targets.L ≤ floorBarrier (sfloor + s) := by
      exact (hSfloor (sfloor + s) (hS_sfloor.trans
        (le_add_of_nonneg_right hs))).le
    have hcomp := hfloorAll (sfloor + s) helapsed x
    calc
      targets.L ≤ floorBarrier (sfloor + s) := hbarrier
      _ ≤ floorData.q (sfloor + s) x := hcomp
      _ = ceilingData.q s x := by
        rw [floorData.eq_global helapsed x, ceilingData.eq_global hs x]
        apply congrArg (fun time : ℝ =>
          wholeLineCauchyGlobalU p u₀ time x)
        dsimp [t₁]
        ring
  let ceilingRate : ℝ :=
    chiPosRectangleCeilingRate p targets.L targets.Araw old.M
  let ceilingBarrier : ℝ → ℝ :=
    chiPosTargetCeiling targets.Araw old.M ceilingRate
  have hceilingRate : 0 < ceilingRate := by
    exact chiPosRectangleCeilingRate_pos
      (zero_lt_one.trans_le targets.one_le_Araw)
      (targets.Araw_lt_A.trans targets.A_lt_M)
      targets.ceiling_raw_margin
  have hceilingInit : ∀ x, ceilingData.q 0 x ≤ ceilingBarrier 0 := by
    intro x
    rw [show ceilingBarrier 0 = old.M by simp [ceilingBarrier]]
    exact hceilingDataM le_rfl x
  have hceilingRange : ∀ s, 0 ≤ s →
      ceilingBarrier s ∈ Set.Icc (0 : ℝ) H := by
    intro s hs
    have hge : targets.Araw ≤ ceilingBarrier s :=
      chiPosTargetCeiling_ge_target
        (targets.Araw_lt_A.trans targets.A_lt_M).le
    have hle : ceilingBarrier s ≤ old.M :=
      chiPosTargetCeiling_le_start
        (targets.Araw_lt_A.trans targets.A_lt_M).le hceilingRate.le hs
    exact ⟨(zero_le_one.trans targets.one_le_Araw).trans hge,
      hle.trans hMH⟩
  have hceilingAll : ∀ s, 0 ≤ s → ∀ x,
      ceilingData.q s x ≤ ceilingBarrier s := by
    apply ceilingData.le_of_weighted_supersolution
      (Dlo := targets.L ^ p.γ) (a := ceilingBarrier) hchi hH
    · rw [continuous_iff_continuousAt]
      intro s
      exact (chiPosTargetCeiling_hasDerivAt
        targets.Araw old.M ceilingRate s).continuousAt
    · exact hceilingRange
    · exact hceilingInit
    · intro s hs
      exact (chiPosTargetCeiling_hasDerivAt
        targets.Araw old.M ceilingRate s).differentiableAt.hasDerivAt
    · intro s x hs
      exact ceilingData.frozenElliptic_ge_of_ge
        (ell := targets.L) (s := s) (x := x) hH
        (old.ell_pos.trans targets.ell_lt_L).le hceilingDataL hs
    · intro s hs
      exact targets.ceiling_weighted_supersolution hcritical hchi.le
        hchi_lt old.ell_pos hs.le
  have hceilingTend : Tendsto ceilingBarrier atTop (nhds targets.Araw) := by
    exact chiPosTargetCeiling_tendsto_target hceilingRate
  have hceilingNhd : Set.Iio targets.A ∈ nhds targets.Araw :=
    Iio_mem_nhds targets.Araw_lt_A
  obtain ⟨Sceiling, hSceiling⟩ := eventually_atTop.1
    (hceilingTend.eventually hceilingNhd)
  let sceiling : ℝ := max Sceiling 0
  have hsceiling : 0 ≤ sceiling := le_max_right Sceiling 0
  have hS_sceiling : Sceiling ≤ sceiling := le_max_left Sceiling 0
  let new : ChiPosWholeLineRectangle p
      (wholeLineCauchyGlobalU p u₀) :=
    { ell := targets.L
      M := targets.A
      start := t₁ + sceiling
      ell_pos := old.ell_pos.trans targets.ell_lt_L
      ell_lt_one := targets.L_lt_Lraw.trans_le targets.Lraw_le_one
      one_lt_M := targets.one_le_Araw.trans_lt targets.Araw_lt_A
      floor_margin := targets.next_floor_margin
      ceiling_margin := targets.next_ceiling_margin
      bounds := by
        intro t ht x
        let s : ℝ := t - t₁
        have hs : 0 ≤ s := by
          dsimp [s]
          linarith
        have hsc : sceiling ≤ s := by
          dsimp [s]
          linarith
        have hlower := hceilingDataL hs x
        have hupperComp := hceilingAll s hs x
        have hupperBarrier : ceilingBarrier s ≤ targets.A :=
          (hSceiling s (hS_sceiling.trans hsc)).le
        have heq : t₁ + s = t := by dsimp [s]; ring
        rw [ceilingData.eq_global hs x, heq] at hlower hupperComp
        exact ⟨hlower, hupperComp.trans hupperBarrier⟩ }
  refine ⟨⟨new, ?_⟩⟩
  exact
    { ell_le := targets.ell_lt_L.le
      M_le := targets.A_lt_M.le
      floor_budget := targets.floor_delta
      ceiling_budget := targets.ceiling_delta }
