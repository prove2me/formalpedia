-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousLadderIncrementRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:52:16.013753+00:00
-- url     : https://prove2.me/submissions/bee9742f-b12c-445a-811f-6ed24f79c9a9

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (hf : ∀ᵐ w ∂P, ∀ r, inverseLocalTime L r w ≠ ⊤)
    (s t : NNReal) (D : Set Omega)
    (hD : @MeasurableSet Omega (InformationAtStop F (fun w => inverseLocalTime L s w)) D)
    (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
    let ladder : NNReal → Omega → NNReal × NNReal := fun r w =>
      ((inverseLocalTime L r w).untopD 0,
        (runningMaximum X ((inverseLocalTime L r w).untopD 0) w).toNNReal)
    P {w | w ∈ D ∧ ladder (s+t) w - ladder s w ∈ B} =
      P D * P {w | ladder t w ∈ B} := by
  classical
  dsimp only
  let T : Omega → WithTop NNReal := fun w => inverseLocalTime L s w
  let R (r : NNReal) (w : Omega) := (inverseLocalTime L r w).untopD 0
  let path := NNReal → Real × Real × NNReal
  let A : NNReal → path → Real := fun r z => (z r).1
  let C : NNReal → path → NNReal := fun r z => (z r).2.2
  obtain ⟨G,hG,hGval⟩ :=
    Kyprianou.Ch06.WorkerC.measurableInverseEvaluation A C
      (fun r => (measurable_pi_apply r).fst)
      (fun r => (measurable_pi_apply r).snd.snd) t
  let H : path → NNReal × NNReal := fun z => ((G z).1.untopD 0,(G z).2.toNNReal)
  have hH : Measurable H := ((WithTop.measurable_untopD 0).comp hG.fst).prodMk
    (measurable_real_toNNReal.comp hG.snd)
  have hpath : ∀ᵐ w ∂P,
      (∀ r, inverseLocalTime L r w = (R r w : WithTop NNReal)) ∧
      (∀ r, L (R r w) w = r) ∧
      (∀ r, X (R r w) w = runningMaximum X (R r w) w) ∧
      (∀ r, BddAbove ((fun u : NNReal => X u w) '' Icc 0 r)) ∧
      Monotone (fun r => L r w) ∧ Continuous (fun r => L r w) ∧ L 0 w = 0 ∧
      (∀ r, ContinuousWithinAt (fun u => X u w) (Ici r) r) ∧ X 0 w = 0 := by
    filter_upwards [hf,hCont,hL.2.2.2.1,hX.2.2.2.2,hX.2.1] with w hw hc hl hx hz
    have hR (r : NNReal) : inverseLocalTime L r w = (R r w : WithTop NNReal) := by
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hw r)
      change inverseLocalTime L r w = (↑((inverseLocalTime L r w).untopD 0) : WithTop NNReal)
      rw [← hu,WithTop.untopD_coe]
    have hb (r : NNReal) : BddAbove ((fun u : NNReal => X u w) '' Icc 0 r) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun u => X u w) (fun u => (hx u).1) (fun u => by
          rcases (hx u).2 with h | h
          · subst u
            exact ⟨X 0 w,by simp⟩
          · exact h) r
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hlevel (r : NNReal) : L (R r w) w = r :=
      (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hl.2.1 hc.1 hc.2 r
        (R r w) (hR r)).1
    have hcontact (r : NNReal) : X (R r w) w = runningMaximum X (R r w) w :=
      Kyprianou.Ch06.WorkerC.continuousInverseContact X L w (fun u => (hx u).1)
        hb hl.2.1 hl.2.2 r (R r w) (hR r) (hlevel r)
    exact ⟨hR,hlevel,hcontact,hb,hl.2.1,hc.1,hc.2,fun r => (hx r).1,hz⟩
  have hbad : P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
      runningMaximum X ((T w).untopD 0) w} = 0 := by
    rw [← measure_empty (μ := P)]
    apply measure_congr
    filter_upwards [hpath] with w hw
    exact propext (iff_false_intro (fun h => h.2 (hw.2.2.1 s)))
  have hOrig : ∀ᵐ w ∂P, H (OriginalLocalTimeTriple X L w) =
      (R t w,(runningMaximum X (R t w) w).toNNReal) := by
    filter_upwards [hpath] with w hw
    obtain ⟨hR,hlevel,hcontact,hb,hm,hc,h0,hx,hz⟩ := hw
    let z := OriginalLocalTimeTriple X L w
    have hA : ∀ r, A r z = X r w := fun _ => rfl
    have hC : ∀ r, C r z = L r w := by intro r; simp [C,z,OriginalLocalTimeTriple,h0]
    have hcm : Monotone (fun r => C r z) := by
      intro a b hab; change C a z ≤ C b z; rw [hC,hC]; exact hm hab
    have har : ∀ r, ContinuousWithinAt (fun u => A u z) (Ici r) r := hx
    have hi : inverseLocalTime C t z = inverseLocalTime L t w := by
      unfold inverseLocalTime
      simp only [hC]
    obtain ⟨h1,h2⟩ := hGval z hcm har
    rw [hi,hR t] at h1 h2
    change ((G z).1.untopD 0,(G z).2.toNNReal) = _
    rw [h1,WithTop.untopD_coe,h2 (R t w) rfl,hA,hcontact t]
  have hShift : ∀ᵐ w ∂P, H (ShiftedLocalTimeTriple X L T w) =
      (R (s+t) w,(runningMaximum X (R (s+t) w) w).toNNReal) -
        (R s w,(runningMaximum X (R s w) w).toNNReal) := by
    filter_upwards [hpath,hf] with w hw hfin
    obtain ⟨hR,hlevel,hcontact,hb,hm,hc,h0,hx,hz⟩ := hw
    let u := R s w
    let v := R (s+t) w
    let z := ShiftedLocalTimeTriple X L T w
    have htf : T w ≠ ⊤ := hfin s
    have hA (r : NNReal) : A r z = X (u+r) w-X u w := by
      simp [A,z,ShiftedLocalTimeTriple,T,R,u,htf]
    have hC (r : NNReal) : C r z = L (u+r) w-s := by
      simp [C,z,ShiftedLocalTimeTriple,T,R,u,htf,hlevel s]
    obtain ⟨huv,hi⟩ := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hm hc h0
      s u (hR s)).2 t v (hR (s+t))
    have hcm : Monotone (fun r => C r z) := by
      intro a b hab
      change C a z ≤ C b z
      rw [hC,hC]
      exact tsub_le_tsub_right (hm (add_le_add_right hab u)) _
    have har : ∀ r, ContinuousWithinAt (fun q => A q z) (Ici r) r := by
      intro r
      have he : (fun q => A q z) = fun q => X (u+q) w-X u w := funext hA
      rw [he]
      apply ContinuousWithinAt.sub _ continuousWithinAt_const
      apply (hx (u+r)).comp _ _
      · exact (continuous_const.add continuous_id).continuousWithinAt
      · intro q hq
        exact add_le_add_right hq u
    have hie : inverseLocalTime C t z =
        inverseLocalTime (fun r w' => L (u+r) w' - s) t w := by
      unfold inverseLocalTime
      simp only [hC]
    obtain ⟨h1,h2⟩ := hGval z hcm har
    rw [hie,hi] at h1 h2
    have huv' : u + (v-u) = v := add_tsub_cancel_of_le huv
    have hnonneg (r : NNReal) : 0 ≤ runningMaximum X r w := by
      rw [← hz]
      exact le_csSup (hb r) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hheight : runningMaximum X u w ≤ runningMaximum X v w := by
      rw [← hcontact s]
      exact le_csSup (hb v) ⟨u,⟨zero_le,huv⟩,rfl⟩
    change ((G z).1.untopD 0,(G z).2.toNNReal) = _
    rw [h1,WithTop.untopD_coe,h2 (v-u) rfl,hA,huv']
    change (v-u,(X v w-X u w).toNNReal) =
      (v-u,(runningMaximum X v w).toNNReal-(runningMaximum X u w).toNNReal)
    rw [hcontact (s+t),hcontact s]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hheight),
      NNReal.coe_sub (Real.toNNReal_mono hheight),
      Real.coe_toNNReal _ (hnonneg v),Real.coe_toNNReal _ (hnonneg u)]
  have hreg := hL.2.2.2.2.2.1 T
    (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hL hComplete s).1
    hbad D hD (H ⁻¹' B) (hH hB)
  have he1 : {w | T w ≠ ⊤ ∧ w ∈ D ∧ ShiftedLocalTimeTriple X L T w ∈ H ⁻¹' B}
      =ᵐ[P] {w | w ∈ D ∧
        (R (s+t) w,(runningMaximum X (R (s+t) w) w).toNNReal) -
          (R s w,(runningMaximum X (R s w) w).toNNReal) ∈ B} := by
    filter_upwards [hShift,hf] with w hw hfin
    apply propext
    change (T w ≠ ⊤ ∧ w ∈ D ∧ H (ShiftedLocalTimeTriple X L T w) ∈ B) ↔
      (w ∈ D ∧ (R (s+t) w,(runningMaximum X (R (s+t) w) w).toNNReal) -
        (R s w,(runningMaximum X (R s w) w).toNNReal) ∈ B)
    rw [hw]
    have ht : T w ≠ ⊤ := hfin s
    exact and_iff_right ht
  have he2 : {w | T w ≠ ⊤ ∧ w ∈ D} =ᵐ[P] D := by
    filter_upwards [hf] with w hw
    apply propext
    change (T w ≠ ⊤ ∧ w ∈ D) ↔ w ∈ D
    have ht : T w ≠ ⊤ := hw s
    simp [ht]
  have he3 : {w | OriginalLocalTimeTriple X L w ∈ H ⁻¹' B}
      =ᵐ[P] {w | (R t w,(runningMaximum X (R t w) w).toNNReal) ∈ B} := by
    filter_upwards [hOrig] with w hw
    apply propext
    change H (OriginalLocalTimeTriple X L w) ∈ B ↔ _
    rw [hw]
    rfl
  rw [measure_congr he1,measure_congr he2,measure_congr he3] at hreg
  exact hreg
