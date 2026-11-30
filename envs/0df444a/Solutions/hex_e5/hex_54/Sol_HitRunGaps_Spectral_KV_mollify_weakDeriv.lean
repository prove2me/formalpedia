-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.mollify_weakDeriv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:05:53.603916+00:00
-- url     : https://prove2.me/submissions/547c4e8b-e375-47b2-b073-441dd14d0420

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
open MeasureTheory
open scoped Convolution

namespace KVAux_mollify
open HitRunGaps.Spectral

lemma multiIndexList_single {n : ℕ} (i : Fin n) :
    HunterPDE.Shared.multiIndexList (Pi.single i 1 : Fin n → ℕ) = [i] := by
  unfold HunterPDE.Shared.multiIndexList
  have : [i] = List.replicate 1 i := rfl
  rw [this, List.eq_replicate_iff]
  constructor
  · rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [← List.ofFn_eq_map, List.sum_ofFn]
    simp
  · intro b hb
    simp only [List.mem_flatMap, List.mem_replicate] at hb
    obtain ⟨a, -, h1, h2⟩ := hb
    by_cases hai : a = i
    · rw [h2, hai]
    · simp [hai] at h1

lemma multiDeriv_single {n : ℕ} (φ : Space n → ℝ) (i : Fin n) :
    HunterPDE.Shared.multiDeriv φ (Pi.single i 1) = HunterPDE.Shared.partialDeriv φ i := by
  unfold HunterPDE.Shared.multiDeriv
  rw [multiIndexList_single]
  rfl

/-- derivative of a mollification -/
lemma partialDeriv_conv {n : ℕ} (ψ : ContDiffBump (0 : Space n)) (F : Space n → ℝ)
    (hF : LocallyIntegrable F volume) (x : Space n) (i : Fin n) :
    HunterPDE.Shared.partialDeriv
        (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) i x =
      ∫ t, fderiv ℝ (ψ.normed volume) (x - t) (EuclideanSpace.single i 1) * F t := by
  set ρ := ψ.normed volume
  have hρc : HasCompactSupport ρ := ψ.hasCompactSupport_normed
  have hρs : ContDiff ℝ 1 ρ := ψ.contDiff_normed
  have hflip : (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) =
      F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ρ := (convolution_flip _).symm
  rw [HunterPDE.Shared.partialDeriv, hflip]
  have hd := hρc.hasFDerivAt_convolution_right ((ContinuousLinearMap.lsmul ℝ ℝ).flip) hF hρs x
  rw [hd.fderiv]
  rw [convolution_precompR_apply _ hF (hρc.fderiv ℝ) (hρs.continuous_fderiv one_ne_zero)]
  rw [convolution_def]
  congr 1 with t

lemma isTest_reflect {n : ℕ} {K : Set (Space n)} (ψ : ContDiffBump (0 : Space n))
    {x : Space n} (hx : Metric.closedBall x ψ.rOut ⊆ K) :
    HunterPDE.Shared.IsTestFunction K (fun y => ψ.normed volume (x - y)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ψ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  · have := ψ.hasCompactSupport_normed (μ := volume)
    exact this.comp_homeomorph (Homeomorph.subLeft x)
  · intro y hy
    apply hx
    have h1 : tsupport ((ψ.normed volume) ∘ (Homeomorph.subLeft x)) =
        (Homeomorph.subLeft x) ⁻¹' tsupport (ψ.normed volume) :=
      tsupport_comp_eq_preimage (ψ.normed volume) (Homeomorph.subLeft x)
    change y ∈ tsupport ((ψ.normed volume) ∘ (Homeomorph.subLeft x)) at hy
    rw [h1, ψ.tsupport_normed_eq] at hy
    simp only [Set.mem_preimage, Homeomorph.subLeft_apply, Metric.mem_closedBall,
      dist_zero_right] at hy
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact hy

lemma partialDeriv_reflect {n : ℕ} (ψ : ContDiffBump (0 : Space n)) (x y : Space n) (i : Fin n) :
    HunterPDE.Shared.partialDeriv (fun y => ψ.normed volume (x - y)) i y =
      - fderiv ℝ (ψ.normed volume) (x - y) (EuclideanSpace.single i 1) := by
  have hρ : Differentiable ℝ (ψ.normed volume) :=
    (ψ.contDiff_normed (n := 1)).differentiable one_ne_zero
  have h := ((hρ (x - y)).hasFDerivAt).comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  rw [HunterPDE.Shared.partialDeriv, (show (fun y => ψ.normed volume (x - y)) =
    (ψ.normed volume) ∘ (fun y => x - y) from rfl), h.fderiv]
  simp


lemma intOn_L2 {n : ℕ} {K : Set (Space n)} (hbdd : Bornology.IsBounded K) (u : L2 K) :
    Integrable (fun y => u y) (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
  exact (Lp.memLp u).integrable one_le_two

lemma locInt_ind {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (u : L2 K) : LocallyIntegrable (K.indicator (fun y => u y)) volume :=
  ((integrable_indicator_iff hopen.measurableSet).2 (intOn_L2 hbdd u)).locallyIntegrable

/-- Core identity: derivative of the mollified extension, rewritten via a test function. -/
lemma pd_eq {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    (u : L2 K) (ψ : ContDiffBump (0 : Space n)) (x : Space n) (i : Fin n) :
    HunterPDE.Shared.partialDeriv
        (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (fun y => u y)) i x =
      - ∫ t in K, u t * HunterPDE.Shared.partialDeriv (fun y => ψ.normed volume (x - y)) i t := by
  rw [partialDeriv_conv ψ _ (locInt_ind hopen hbdd u)]
  have : (fun t => fderiv ℝ (ψ.normed volume) (x - t) (EuclideanSpace.single i 1) *
      K.indicator (fun y => u y) t) =
      K.indicator (fun t => fderiv ℝ (ψ.normed volume) (x - t) (EuclideanSpace.single i 1) * u t) := by
    ext t
    by_cases ht : t ∈ K <;> simp [ht]
  rw [this, integral_indicator hopen.measurableSet, ← integral_neg]
  congr 1 with t
  rw [partialDeriv_reflect]
  ring

lemma conv_eq {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (u : L2 K) (ψ : ContDiffBump (0 : Space n)) (x : Space n) :
    (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (fun y => u y)) x =
      ∫ t in K, u t * ψ.normed volume (x - t) := by
  rw [convolution_eq_swap]
  have : (fun t => (ContinuousLinearMap.lsmul ℝ ℝ) (ψ.normed volume (x - t))
      (K.indicator (fun y => u y) t)) =
      K.indicator (fun t => u t * ψ.normed volume (x - t)) := by
    ext t
    by_cases ht : t ∈ K <;> simp [ht, mul_comm]
  rw [this, integral_indicator hopen.measurableSet]

end KVAux_mollify

open HitRunGaps.Spectral HitRunGaps.Spectral.KV in
theorem solution {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (f : H1 K) (ψ : ContDiffBump (0 : Space n)) {x : Space n}
    (hx : Metric.closedBall x ψ.rOut ⊆ K) (i : Fin n) :
    HunterPDE.Shared.partialDeriv
        (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (fun y => f.val y)) i x =
      (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          K.indicator (fun y => f.grad i y)) x := by
  rw [KVAux_mollify.pd_eq hopen hbdd, KVAux_mollify.conv_eq hopen]
  have hw := (f.weak i).2.2 _ (KVAux_mollify.isTest_reflect ψ hx)
  rw [KVAux_mollify.multiDeriv_single] at hw
  simp only [Finset.sum_pi_single', Finset.mem_univ, if_true, pow_one] at hw
  rw [hw]
  ring
