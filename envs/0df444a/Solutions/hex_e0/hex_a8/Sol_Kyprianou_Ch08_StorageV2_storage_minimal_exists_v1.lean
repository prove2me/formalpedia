-- Prove2me | solution 1 for Kyprianou.Ch08.StorageV2.storage_minimal_exists_v1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:34:26.155879+00:00
-- url     : https://prove2.me/submissions/babc3cd9-b42b-47ee-8938-c1bf327b1349

import Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StorageV2_original_measurable_allpath_cadlag_version
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Theorems.hex_bd.hex_c5.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_regular
import Theorems.hex_be.hex_22.Thm_Kyprianou_Ch08_StorageV2_fixed_point_regulators_post_support
import Theorems.hex_c0.hex_d6.Thm_Kyprianou_Ch08_StorageV2_capped_regulators_coordinate_measurable
import Theorems.hex_9f.hex_dd.Thm_Kyprianou_Ch08_StorageV2_storage_negative_time_extension

set_option autoImplicit false
open MeasureTheory Set Function Filter Topology ProbabilityTheory
open Kyprianou.Ch08 Kyprianou.Ch08.StorageV2 Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology

private theorem regulatorMeasure_of_bundled {Ω : Type} (A : Ω → StieltjesFunction ℝ)
    (ω : Ω) (hA : ∀ t ≤ 0, A ω t = 0) :
    storageRegulatorStieltjes (fun s w => A w (s : ℝ)) ω = (A ω).measure := by
  have he : (fun t : ℝ => A ω (t.toNNReal : ℝ)) = ⇑(A ω) := by
    funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [Real.toNNReal_of_nonpos ht, NNReal.coe_zero, hA 0 le_rfl, hA t ht]
    · rw [Real.coe_toNNReal t ht.le]
  have hm : Monotone (fun t : ℝ => A ω (t.toNNReal : ℝ)) := he.symm ▸ (A ω).mono
  unfold storageRegulatorStieltjes
  rw [dif_pos hm]
  have hEq : hm.stieltjesFunction = A ω := by
    ext t
    rw [hm.stieltjesFunction_eq, he, (A ω).rightLim_eq]
  rw [hEq]

private theorem stieltjes_interval_constant (A : StieltjesFunction ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) (E : Set ℝ)
    (hE : A.measure E = 0) (hsub : Ioc (s : ℝ) (t : ℝ) ⊆ E) :
    A (s : ℝ) = A (t : ℝ) := by
  have h := measure_mono (μ := A.measure) hsub
  rw [hE, A.measure_Ioc] at h
  exact le_antisymm (A.mono (by exact_mod_cast hst))
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp h)))

private theorem bundle_cadlag (A : StieltjesFunction ℝ) : IsCadlag (fun t : ℝ≥0 => A (t : ℝ)) := by
  intro t
  refine ⟨(A.right_continuous t).comp NNReal.continuous_coe.continuousWithinAt
    (fun _ hs => by exact_mod_cast hs), ?_⟩
  have hm : Monotone (fun t : ℝ≥0 => A (t : ℝ)) :=
    fun _ _ h => A.mono (by exact_mod_cast h)
  exact ⟨leftLim (fun t : ℝ≥0 => A (t : ℝ)) t, hm.tendsto_leftLim t⟩

theorem solution :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (x c : ℝ), 0 < x → x < c →
      Nonempty (MinimalCappedStorage P (fun t w => -D.X t w) x c) := by
  classical
  intro Ω m P iP D x c hx hxc
  have hc : 0 < c := hx.trans hxc
  obtain ⟨Z, hZm, hZ0, hZc, hZe⟩ := original_measurable_allpath_cadlag_version P D.X D.levy
  obtain ⟨N, hNsub, hNm, hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hZe)
  have hSame (ω : Ω) (hω : ω ∈ Nᶜ) (t : ℝ≥0) : Z t ω = D.X t ω := by
    suffices h : ∀ s, Z s ω = D.X s ω by exact h t
    by_contra h
    exact hω (hNsub h)
  let y : Ω → ℝ → ℝ := fun ω t => x - Z t.toNNReal ω
  have hyp (ω : Ω) := storage_negative_time_extension (fun t => Z t ω) (hZc ω)
    (congrFun hZ0 ω) x c hx.le hxc.le hc
  have hy (ω : Ω) : PathHyp (y ω) c := (hyp ω).1
  have hf (ω : Ω) : FP (y ω) c (Lst (y ω) c) (Rst (y ω) c) :=
    (cadlag_capped_skorokhod_fixed_point (y ω) c (hy ω)).1
  choose U L hU hL hUs hLs using fun ω =>
    fixed_point_regulators_post_support (y ω) c (Lst (y ω) c) (Rst (y ω) c) (hf ω) hc (hy ω).rc
  let u : ℝ≥0 → Ω → ℝ := fun t w => U w t
  let l : ℝ≥0 → Ω → ℝ := fun t w => L w t
  let Y : ℝ≥0 → Ω → ℝ := fun t w => y w t - u t w + l t w
  have hB (ω : Ω) (t : ℝ) : y ω t - U ω t + L ω t ∈ Icc (0 : ℝ) c := by
    rw [show U ω t = Lst (y ω) c t from congrFun (hU ω) t,
        show L ω t = Rst (y ω) c t from congrFun (hL ω) t]
    exact (fixed_point_regulators_regular (y ω) c _ _ (hf ω) hc (hy ω).rc).2.2.2.2 t
  have hms (t : ℝ≥0) : Measurable (u t) ∧ Measurable (l t) := by
    have h := capped_regulators_coordinate_measurable y c hy
      (fun s => measurable_const.sub (hZm s.toNNReal)) (t : ℝ)
    have eU : u t = fun w => Lst (y w) c (t : ℝ) :=
      funext fun w => congrFun (hU w) (t : ℝ)
    have eL : l t = fun w => Rst (y w) c (t : ℝ) :=
      funext fun w => congrFun (hL w) (t : ℝ)
    rw [eU, eL]
    exact h
  have hYm (t : ℝ≥0) : Measurable (Y t) := by
    convert (((measurable_const (a := x)).sub (hZm t)).sub (hms t).1).add (hms t).2 using 1
    ext w
    simp only [Y, y, Real.toNNReal_coe, Pi.add_apply, Pi.sub_apply]
  have huz (ω : Ω) (t : ℝ) (ht : t ≤ 0) : U ω t = 0 := by
    rw [show U ω t = Lst (y ω) c t from congrFun (hU ω) t]
    exact ((hyp ω).2 t ht).1
  have hlz (ω : Ω) (t : ℝ) (ht : t ≤ 0) : L ω t = 0 := by
    rw [show L ω t = Rst (y ω) c t from congrFun (hL ω) t]
    exact ((hyp ω).2 t ht).2
  have hUμ (ω : Ω) : storageRegulatorStieltjes u ω = (U ω).measure :=
    regulatorMeasure_of_bundled U ω (huz ω)
  have hLμ (ω : Ω) : storageRegulatorStieltjes l ω = (L ω).measure :=
    regulatorMeasure_of_bundled L ω (hlz ω)
  have hUaway (ω : Ω) : (U ω).measure {s : ℝ | y ω s - U ω s + L ω s < c} = 0 := by
    simpa only [hU ω, hL ω] using hUs ω
  have hLaway (ω : Ω) : (L ω).measure {s : ℝ | 0 < y ω s - U ω s + L ω s} = 0 := by
    simpa only [hU ω, hL ω] using hLs ω
  have hRealWork (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
      Y t.toNNReal ω = y ω t - U ω t + L ω t := by
    simp only [Y, u, l, Real.coe_toNNReal t ht]
  refine ⟨{ nonnegativeInitial := hx.le
            initialWithinCapacity := hxc.le
            good := Nᶜ
            goodMeasurable := hNm.compl
            goodAlmostSure := measure_eq_zero_iff_ae_notMem.mp hNzero
            goodCadlag := ?_
            workload := Y
            lowerRegulator := l
            upperRegulator := u
            workloadMeasurable := hYm
            lowerMeasurable := fun t => (hms t).2
            upperMeasurable := fun t => (hms t).1
            lowerInitiallyZero := fun ω _ => hlz ω 0 le_rfl
            upperInitiallyZero := fun ω _ => huz ω 0 le_rfl
            balance := ?_
            range := fun t ω _ => hB ω t
            lowerMonotone := fun ω _ s t hst => (L ω).mono (by exact_mod_cast hst)
            upperMonotone := fun ω _ s t hst => (U ω).mono (by exact_mod_cast hst)
            lowerContact := ?_
            upperContact := ?_
            regulatorWorkloadCadlag := ?_
            lowerPostContact := ?_
            upperPostContact := ?_ }⟩
  · intro ω hω
    refine ⟨fun t => ?_, fun t _ => ?_⟩
    · convert (hZc ω t).1.neg using 1
      ext s
      simp only [Pi.neg_apply, hSame ω hω]
    · obtain ⟨z, hz⟩ := (hZc ω t).2
      exact ⟨-z, by simpa only [hSame ω hω] using hz.neg⟩
  · intro t ω hω
    simp only [Y, y, Real.toNNReal_coe, hSame ω hω]
    ring
  · intro ω hω s t hst hh
    refine stieltjes_interval_constant (L ω) s t hst _ (hLaway ω) ?_
    intro z hz
    have hz0 : 0 ≤ z := s.coe_nonneg.trans hz.1.le
    have hw := hh z.toNNReal (by simpa using Real.toNNReal_mono hz.1.le)
      (by simpa using Real.toNNReal_mono hz.2)
    simpa only [mem_ofPred_eq, ← hRealWork ω hz0] using hw
  · intro ω hω s t hst hh
    refine stieltjes_interval_constant (U ω) s t hst _ (hUaway ω) ?_
    intro z hz
    have hz0 : 0 ≤ z := s.coe_nonneg.trans hz.1.le
    have hw := hh z.toNNReal (by simpa using Real.toNNReal_mono hz.1.le)
      (by simpa using Real.toNNReal_mono hz.2)
    simpa only [mem_ofPred_eq, ← hRealWork ω hz0] using hw
  · intro ω hω
    have huc := bundle_cadlag (U ω)
    have hlc := bundle_cadlag (L ω)
    refine ⟨?_, hlc, huc⟩
    intro t
    refine ⟨?_, ?_⟩
    · have hxconst : ContinuousWithinAt (fun _ : ℝ≥0 => x) (Ici t) t := continuousWithinAt_const
      convert ((hxconst.sub (hZc ω t).1).sub (huc t).1).add (hlc t).1 using 1
      ext s
      simp only [Y, y, Real.toNNReal_coe, Pi.add_apply, Pi.sub_apply, u, l]
    · obtain ⟨z, hz⟩ := (hZc ω t).2
      obtain ⟨zu, hzu⟩ := (huc t).2
      obtain ⟨zl, hzl⟩ := (hlc t).2
      exact ⟨x - z - zu + zl, by simpa only [Y, y, Real.toNNReal_coe] using
        (((tendsto_const_nhds.sub hz).sub hzu).add hzl)⟩
  · intro ω hω
    rw [hLμ]
    exact measure_mono_null (fun t ht => by simpa only [mem_ofPred_eq, ← hRealWork ω ht.1] using ht.2) (hLaway ω)
  · intro ω hω
    rw [hUμ]
    exact measure_mono_null (fun t ht => by simpa only [mem_ofPred_eq, ← hRealWork ω ht.1] using ht.2) (hUaway ω)
