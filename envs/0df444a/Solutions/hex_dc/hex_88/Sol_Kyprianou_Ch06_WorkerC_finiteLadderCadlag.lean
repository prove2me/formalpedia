-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.finiteLadderCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:51:36.005135+00:00
-- url     : https://prove2.me/submissions/41c0c915-4898-43d5-9dc3-9666daccd18e

import Theorems.hex_0b.hex_76.Thm_Kyprianou_Ch06_WorkerC_finiteLadderMeasurableMonotone
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Topology.Order.LeftRightLim
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    (∀ᵐ omega ∂P, ∀ t : NNReal, inverseLocalTime L t omega ≠ ⊤) →
      (∀ᵐ omega ∂P, ∀ t : NNReal,
        ContinuousWithinAt (fun s : NNReal => ladder s omega)
          (Set.Ici t) t ∧
        (t = 0 ∨ ∃ x : NNReal × NNReal,
          Tendsto (fun s : NNReal => ladder s omega)
            (nhdsWithin t (Set.Iio t)) (nhds x))) := by
  dsimp only
  intro hfin
  have hm := (Kyprianou.Ch06.WorkerC.finiteLadderMeasurableMonotone
    P F X L hX hLocal hComplete hAdapted hIndependentOfPast hfin).2
  filter_upwards [hfin, hm, hX.2.2.2.2] with w hw hmono hpath
  let T : NNReal → NNReal := fun s => (inverseLocalTime L s w).untopD 0
  let M : NNReal → Real := fun t => runningMaximum X t w
  have hTmono : Monotone T := hmono.1
  have hHmono : Monotone (fun s => (M (T s)).toNNReal) := hmono.2
  have hTcoe (s : NNReal) : (T s : WithTop NNReal) = inverseLocalTime L s w := by
    dsimp [T]
    cases h : inverseLocalTime L s w using WithTop.recTopCoe with
    | top => exact (hw s h).elim
    | coe u => rfl
  have hTcontinuous (s : NNReal) : ContinuousWithinAt T (Ici s) s := by
    change Tendsto T (nhdsWithin s (Ici s)) (nhds (T s))
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact ha.trans_le (hTmono hu)
    · intro b hb
      have hlt : inverseLocalTime L s w < (b : WithTop NNReal) := by
        rw [← hTcoe]
        exact_mod_cast hb
      have hex : ∃ v : NNReal, v < b ∧ s < L v w := by
        by_contra hn
        apply (not_le_of_gt hlt)
        unfold inverseLocalTime
        apply le_sInf
        rintro _ ⟨v, hv, rfl⟩
        change (b : WithTop NNReal) ≤ (v : WithTop NNReal)
        exact WithTop.coe_le_coe.mpr (le_of_not_gt (fun h => hn ⟨v, h, hv⟩))
      obtain ⟨v, hv, hLv⟩ := hex
      have he : Iio (L v w) ∈ nhdsWithin s (Ici s) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hLv)
      filter_upwards [he] with u hu
      have hle : inverseLocalTime L u w ≤ (v : WithTop NNReal) :=
        sInf_le ⟨v, hu, rfl⟩
      rw [← hTcoe] at hle
      exact (WithTop.coe_le_coe.mp hle).trans_lt hv
  have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hpath u).1) (fun u => by
        rcases (hpath u).2 with h | h
        · subst u
          exact ⟨X 0 w, by simp⟩
        · exact h) t
    obtain ⟨b, hb⟩ := h
    exact ⟨b, fun y ⟨v, hv, hy⟩ => hy ▸ hb ⟨⟨v, hv⟩, rfl⟩⟩
  have hMmono : Monotone M := by
    intro s t hst
    change sSup ((fun u => X u w) '' Icc 0 s) ≤
      sSup ((fun u => X u w) '' Icc 0 t)
    apply csSup_le
    · exact ⟨X 0 w, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact le_csSup (hb t) ⟨u, ⟨hu.1, hu.2.trans hst⟩, rfl⟩
  have hMdom (t : NNReal) : X t w ≤ M t :=
    le_csSup (hb t) ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  have hMrepr (t : NNReal) : M t = ⨆ u : Icc (0 : NNReal) t, X u.1 w := by
    unfold M runningMaximum
    rw [Set.image_eq_range]
    rfl
  have hMrc := AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
    (fun t => X t w) M hMmono hMdom hMrepr (fun t => (hpath t).1)
  intro t
  have hc : ContinuousWithinAt (fun s => M (T s)) (Ici t) t :=
    (hMrc (T t)).comp (hTcontinuous t) (fun u hu => hTmono hu)
  have hh : ContinuousWithinAt (fun s => (M (T s)).toNNReal) (Ici t) t :=
    (show Continuous Real.toNNReal from by fun_prop).continuousAt.comp_continuousWithinAt hc
  constructor
  · exact (hTcontinuous t).prodMk hh
  · right
    exact ⟨(Function.leftLim T t, Function.leftLim (fun s => (M (T s)).toNNReal) t),
      (hTmono.tendsto_leftLim t).prodMk_nhds (hHmono.tendsto_leftLim t)⟩
