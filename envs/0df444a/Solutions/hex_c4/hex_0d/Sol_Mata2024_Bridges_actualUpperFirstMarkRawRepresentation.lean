-- Prove2me | solution 1 for Mata2024.Bridges.actualUpperFirstMarkRawRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:17.798496+00:00
-- url     : https://prove2.me/submissions/f2fcf7e6-6b28-464e-96ef-9774cdc6e064

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3e.hex_45.Thm_Mata2024_Bridges_rawFirstMarkUpperValue
import Theorems.hex_57.hex_c9.Thm_Mata2024_Bridges_stoppedUpperKilledRewardBalance
import Theorems.hex_dd.hex_b1.Thm_Mata2024_Bridges_hresMeasurableAndBounded
import Theorems.hex_dc.hex_94.Thm_Mata2024_Bridges_upperAdaptedStoppedData
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_89.hex_86.Thm_Mata2024_Bridges_occupationOuterIntegrable
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b x q e C : ℝ) (hb : 0 ≤ b) (hq : 0 < q) (hx : x∈Icc 0 b) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖≤C) :
    let H := Hres M q b f
    ∃ (B : (ℝ≥0→ℝ)→WithTop ℝ≥0) (A : (ℝ≥0→ℝ)→ℝ),
      Measurable B ∧ Measurable A ∧ H x=(∫ ω,A (fun t => M.X t ω) ∂P) ∧
      (∀ p : ℝ≥0→ℝ, IsCadlag (fun t => e*p t) → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else e*p x.toNNReal
        (B p:ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0 < s ∧ Function.leftLim Y s < Y s})) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        let s : WithTop ℝ≥0 := B p
        A p=(∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < min T (s:ℝ≥0∞)
              then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0)+
            (if (s:ℝ≥0∞) ≤ T then disc q s else 0)*H (Y (s.untopD 0) ()) := by
  let H := Hres M q b f
  letI : F.IsRightContinuous := M.rightContinuous
  have hmH := (Mata2024.Bridges.hresMeasurableAndBounded M q b C hq hb hC f hf
    (fun z _ => hB z)).1
  obtain ⟨B,A,hmB,hmA,hBst,hClock,hA⟩ :=
    Mata2024.Bridges.rawFirstMarkUpperValue b x q e hb hq f H hf hmH
  let τ (ω : Ω) := B (fun t => M.X t ω)
  let Y := upper M b x
  let T := strictBelow Y 0
  let K (ω : Ω) := ∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0) < min (T ω) (τ ω)
    then Real.exp (-q*t)*f (Y t.toNNReal ω) else 0
  let L (ω : Ω) := (if τ ω≤T ω then disc q (τ ω) else 0)*H (Y ((τ ω).untopD 0) ω)
  have hτ : IsStoppingTime F τ := hBst F M.X M.adapted
  have H0 := Mata2024.Bridges.stoppedUpperKilledRewardBalance M b q C x hb hq hC hx τ hτ f hf hB
  have he : ∀ᵐ ω ∂P,A (fun t => M.X t ω)=K ω+L ω := by
    filter_upwards [M.levy.cadlag_ae] with ω ho
    have H := hA (fun t => M.X t ω) ho (congrFun M.levy.start_zero ω)
    have E : strictBelow (fun t (_ : Unit) => Y t ω) 0 ()=T ω := rfl
    dsimp only at H
    change A (fun t => M.X t ω)=K ω+L ω
    rw [H]
    rfl
  have hK : Integrable K P := by
    obtain ⟨V,U,S,hVa,hUm,hSm,hData⟩ := Mata2024.Bridges.upperAdaptedStoppedData M b x hx τ hτ
    obtain ⟨R,hmR,hR⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P V
      (fun t => (hVa t).mono (F.le t) le_rfl) (by
        filter_upwards [hData,M.levy.cadlag_ae] with ω hD hp t
        have E : (fun t => V t ω)=(fun t => Y t ω) := funext hD.1
        rw [E]
        exact continuousWithinAt_const.sub ((continuousWithinAt_const.max
          ((Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hp
            (congrFun M.levy.start_zero ω)).2.2 t)).sub (hp t).1))
    exact Mata2024.Bridges.occupationOuterIntegrable P q hq Y R
      (fun ω => min (T ω) (τ ω)) (fun ω => min (S ω) (τ ω)) f C hC hf hB hmR
      ((hSm.min hτ).measurable.mono (hSm.min hτ).measurableSpace_le le_rfl)
      (by filter_upwards [hData,hR] with ω hD hR
          exact ⟨fun t => (hD.1 _).symm.trans (hR t).symm,congrArg (fun u => min u (τ ω)) hD.2.1.symm⟩)
  have hL : Integrable L P := by
    obtain ⟨V,U,S,hVa,hUm,hSm,hData⟩ := Mata2024.Bridges.upperAdaptedStoppedData M b x hx τ hτ
    have hJ : Measurable (fun ω => (if τ ω≤S ω then disc q (τ ω) else 0)*H (U ω)) :=
      (Measurable.ite (measurableSet_le (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
        (hSm.measurable.mono hSm.measurableSpace_le le_rfl))
        ((Noba2021.Bridges.discountContinuous q hq).measurable.comp
          (hτ.measurable.mono hτ.measurableSpace_le le_rfl)) measurable_const).mul
          (hmH.comp (hUm.mono hτ.measurableSpace_le le_rfl))
    have HB := (Mata2024.Bridges.hresMeasurableAndBounded M q b C hq hb hC f hf (fun z _ => hB z)).2.1
    have hJ' : Integrable (fun ω => (if τ ω≤S ω then disc q (τ ω) else 0)*H (U ω)) P := by
      refine Integrable.of_bound hJ.aestronglyMeasurable (C/q) (Eventually.of_forall fun ω => ?_)
      split_ifs
      · rw [norm_mul]
        have hdisc := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1 (τ ω)
        have H' : ‖disc q (τ ω)‖≤1 := by
          have hdisc' : 0 ≤ Mata2024.disc q (τ ω) ∧ Mata2024.disc q (τ ω) ≤ 1 := hdisc
          simpa only [Real.norm_eq_abs,abs_of_nonneg hdisc'.1] using hdisc'.2
        exact (mul_le_mul H' (HB (U ω)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · simpa only [zero_mul,norm_zero] using div_nonneg hC hq.le
    refine hJ'.congr ?_
    filter_upwards [hData] with ω hd
    by_cases h : τ ω=⊤
    · simp [L,h,disc]
    · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp h
      have ht' : (τ ω).untopD 0=t := by rw [←ht,WithTop.untopD_coe]
      have HH : U ω=Y t ω := hd.2.2 t ht.symm
      dsimp only [L]
      have hSt : S ω = T ω := hd.2.1
      rw [ht',← HH,hSt]
  refine ⟨B,A,hmB,hmA,?_,hClock,hA⟩
  rw [integral_congr_ae he,integral_add hK hL]
  exact H0
