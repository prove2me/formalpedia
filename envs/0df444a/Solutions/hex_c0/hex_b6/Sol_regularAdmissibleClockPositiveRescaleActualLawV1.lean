-- Prove2me | solution 1 for regularAdmissibleClockPositiveRescaleActualLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:55:52.675583+00:00
-- url     : https://prove2.me/submissions/16f666e4-8733-44b8-9a0f-45b3bc786125

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem positiveClockScaleSupportAux
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (c : NNReal) (hc : 0 < c) (h0 : L 0 w = 0)
    (h : HasLocalTimeSupportAtMaximum X L w) :
    HasLocalTimeSupportAtMaximum X (fun t z => c * L t z) w := by
  obtain ⟨f,hf,hSupport⟩ := h
  have hSupp : f.measure.support = closure (MaximumContactTimes X w) := by
    simpa [h0] using hSupport
  refine ⟨c • f,?_,?_⟩
  · intro t
    change (c:ℝ) * f t = ((c * L t w : NNReal) : ℝ)
    rw [hf t,NNReal.coe_mul]
  · simp only [h0,mul_zero,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero]
    rw [StieltjesFunction.measure_smul,← hSupp]
    have hcz : (c:ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
    ext t
    rw [Measure.mem_support_iff_forall,Measure.mem_support_iff_forall]
    have hPos (A : Set NNReal) : 0 < (c • f.measure) A ↔ 0 < f.measure A := by
      rw [Measure.smul_apply]
      change 0 < (c:ENNReal) * f.measure A ↔ 0 < f.measure A
      simp [pos_iff_ne_zero,hcz]
    exact ⟨fun h A hA => (hPos A).mp (h A hA),fun h A hA => (hPos A).mpr (h A hA)⟩

private theorem positiveClockScaleRegenerationAux
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal) (c : NNReal)
    (h : LocalTimeRegeneration P F X L) :
    LocalTimeRegeneration P F X (fun t w => c * L t w) := by
  intro T hT hContact A hA B hB
  let S (p : NNReal → ℝ × ℝ × NNReal) (t : NNReal) : ℝ × ℝ × NNReal :=
    ((p t).1,(p t).2.1,c * (p t).2.2)
  have hS : Measurable S := by
    apply measurable_pi_lambda
    intro t
    have e : Measurable (fun p : NNReal → ℝ × ℝ × NNReal => p t) := measurable_pi_apply t
    exact e.fst.prodMk (e.snd.fst.prodMk (measurable_const.mul e.snd.snd))
  have hShift (w : Ω) : ShiftedLocalTimeTriple X (fun t z => c * L t z) T w =
      S (ShiftedLocalTimeTriple X L T w) := by
    by_cases htop : T w = ⊤
    · simp [ShiftedLocalTimeTriple,S,htop]
    · simp [ShiftedLocalTimeTriple,S,htop,mul_tsub]
  have hOrig (w : Ω) : OriginalLocalTimeTriple X (fun t z => c * L t z) w =
      S (OriginalLocalTimeTriple X L w) := by
    funext t
    change (X t w, drawdown X t w, c * L t w - c * L 0 w) =
      (X t w, drawdown X t w, c * (L t w - L 0 w))
    rw [mul_tsub]
  simpa only [hShift,hOrig,Set.mem_preimage] using
    h T hT hContact A hA (S ⁻¹' B) (hS hB)

/-- A positive rescaling of an actual regular maximum clock keeps its
admissibility on the same filtration and exactly divides its clock rate. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hReg : IsRegularFor P X 0 (Ici 0)) (c : NNReal) (hc : 0 < c)
    (hLaw : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a * (↑((t.untopD 0:NNReal):ℝ):ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
      Complex.exp (-(↑(r:ℝ):ℂ)*κ a b)) :
    let M (t : NNReal) (w : Ω) := c * L t w
    IsAdmissibleLocalTimeAtMaximum P F X M ∧
    (∀ (r : NNReal) (w : Ω), inverseLocalTime M r w = inverseLocalTime L (r/c) w) ∧
    ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime M r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a * (↑((t.untopD 0:NNReal):ℝ):ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
      Complex.exp (-(↑(r:ℝ):ℂ)*(κ a b / (↑(c:ℝ):ℂ))) := by
  dsimp only
  let M (t : NNReal) (w : Ω) := c * L t w
  obtain ⟨hF,hFrc,hAdapt,hPath,hNonzero,hRegen,hCont,_⟩ := hL
  have hCont' := hCont hReg
  have hInv (r : NNReal) (w : Ω) :
      inverseLocalTime M r w = inverseLocalTime L (r/c) w := by
    have hSet : {t : NNReal | r < c * L t w} = {t | r/c < L t w} := by
      ext t
      change r < c * L t w ↔ r/c < L t w
      rw [div_lt_iff₀ hc,mul_comm (L t w) c]
    simp only [inverseLocalTime,M,hSet]
  have hM : IsAdmissibleLocalTimeAtMaximum P F X M := by
    refine ⟨hF,hFrc,fun t => measurable_const.mul (hAdapt t),?_,?_,
      positiveClockScaleRegenerationAux P F X L c hRegen,?_,?_⟩
    · filter_upwards [hPath,hCont'] with w hw hwC
      exact ⟨fun t => continuousWithinAt_const.mul (hw.1 t),
        fun _ _ ht => mul_le_mul_of_nonneg_left (hw.2.1 ht) hc.le,
        positiveClockScaleSupportAux X L w c hc hwC.2 hw.2.2⟩
    · obtain ⟨t,ht⟩ := hNonzero
      exact ⟨t,by simpa [M,hc.ne'] using ht⟩
    · intro _
      filter_upwards [hCont'] with w hw
      exact ⟨continuous_const.mul hw.1,by simp [M,hw.2]⟩
    · intro hi
      unfold IsRegularFor at hReg
      unfold IsIrregularFor at hi
      exact (zero_ne_one (hi.symm.trans hReg)).elim
  refine ⟨hM,hInv,?_⟩
  intro a b ha hb r
  change (∫ w, let t := inverseLocalTime M r w
      if t = ⊤ then (0:ℂ) else Complex.exp (-(a * (↑((t.untopD 0:NNReal):ℝ):ℂ) +
        b * (↑(runningMaximum X (t.untopD 0) w):ℂ))) ∂P) =
    Complex.exp (-(↑(r:ℝ):ℂ)*(κ a b / (↑(c:ℝ):ℂ)))
  simp_rw [hInv r]
  rw [hLaw a b ha hb (r/c)]
  congr 1
  change -(↑((r/c : NNReal):ℝ):ℂ) * κ a b =
    -(↑(r:ℝ):ℂ) * (κ a b / (↑(c:ℝ):ℂ))
  have hCast : (↑((r/c : NNReal):ℝ):ℂ) = (↑(r:ℝ):ℂ) / (↑(c:ℝ):ℂ) := by
    simp only [NNReal.coe_div,Complex.ofReal_div]
  rw [hCast]
  ring
