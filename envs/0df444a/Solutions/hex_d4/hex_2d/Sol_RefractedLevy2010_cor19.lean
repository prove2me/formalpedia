-- Prove2me | solution 1 for RefractedLevy2010.cor19
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:23:35.422554+00:00
-- url     : https://prove2.me/submissions/594126b1-a650-4969-9427-261622c0b68d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_05.hex_6b.Thm_RefractedLevy2010_Bridges_refractedSpatialShift
import Theorems.hex_09.hex_98.Thm_RefractedLevy2010_Bridges_hasDensityTranslateBack
import Theorems.hex_f4.hex_91.Thm_RefractedLevy2010_Bridges_lowerDensityFromBandExhaustion
import Theorems.hex_c3.hex_11.Thm_RefractedLevy2010_Bridges_translatedLowerAnalyticAssembly
import Theorems.hex_72.hex_38.Thm_RefractedLevy2010_Bridges_occupationDensityLimitLocal
import Theorems.hex_c4.hex_cf.Thm_RefractedLevy2010_Bridges_occupationClockExhaustion
import Theorems.hex_86.hex_33.Thm_RefractedLevy2010_Bridges_upperClockExhaustion
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_0f.hex_2d.Thm_RefractedLevy2010_prop18
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p)
    (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r) :
    HasDensity P U q (fun _ => ⊤) (fullDensity W V δ b p r x) := by
  classical
  letI := X.isProbability
  let an (n : ℕ) : ℝ := (n : ℝ)+(|b|+|x|+1)
  have hAn : Tendsto an atTop atTop :=
    tendsto_atTop_add_const_right atTop (|b|+|x|+1) tendsto_natCast_atTop_atTop
  have hMon : Monotone an := by
    intro i j hij
    exact add_le_add_left (by exact_mod_cast hij : (i : ℝ) ≤ j) _
  have hPos (n : ℕ) : 0 < an n := by dsimp [an]; positivity
  have hnb (n : ℕ) : 0 ≤ an n+b := by
    dsimp [an]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le b,abs_nonneg x]
  have hnx (n : ℕ) : 0 ≤ an n+x := by
    dsimp [an]; linarith [Nat.cast_nonneg (α := ℝ) n,neg_abs_le x,abs_nonneg b]
  let Tn (n : ℕ) := lower U (-an n)
  have hD (n : ℕ) : HasDensity P U q (Tn n)
      (fun y => downDensity W V δ (b+an n) r (x+an n) (y+an n)) := by
    let c := an n
    let Z (t : ℝ≥0) (ω : Ω) := U t ω+c
    have hZ := Bridges.refractedSpatialShift X δ b x c U hU
    have hZU : IsSolution X δ (b+c) (x+c) Z := hZ.1
    have hZl : lower Z 0 = Tn n := by
      simpa only [neg_add_cancel,c,Tn] using (hZ.2.1 (-c)).2
    have hXZ : HasDensity P Z q (lower Z 0) (downDensity W V δ (b+c) r (x+c)) :=
      Bridges.lowerDensityFromBandExhaustion X δ (b+c) (x+c) q hδ (by simpa [add_comm,c] using hnb n)
        (by simpa [add_comm,c] using hnx n) hq W V hW hV p r hp hr Z hZU
        (fun a ha hxa hba => RefractedLevy2010.prop18 X hcomplete δ hδ hBV (b+c) (x+c) Z hZU
          q hq.le W V hW hV a ha (by simpa [add_comm,c] using hnx n) hxa
          (by simpa [add_comm,c] using hnb n) hba)
    rw [hZl] at hXZ
    exact Bridges.hasDensityTranslateBack P U Z q (Tn n) c _ hXZ (hZ.2.2 q (Tn n))
  let Q (t : ℝ≥0) (ω : Ω) := -U t ω
  have hQ (n : ℕ) (ω : Ω) : upper Q (an n) ω = Tn n ω := by
    have he (t : ℝ≥0) : an n < Q t ω ↔ U t ω < -an n := by
      dsimp [Q]; constructor <;> intro H <;> linarith
    simp only [Tn,lower,upper,he]
  have hQR (ω : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Q s ω) (Ici t) t :=
    (hU.2.1.2.1 ω t).neg
  have hQL (ω : Ω) (t : ℝ≥0) (ht : 0 < t) : ∃ v, Tendsto (fun s => Q s ω) (𝓝[<] t) (𝓝 v) := by
    obtain ⟨v,hv⟩ := hU.2.1.2.2 ω t ht
    exact ⟨-v,hv.neg⟩
  obtain ⟨hm,hS⟩ := Bridges.upperClockExhaustion Q hQR hQL an hMon hAn (fun _ => ⊤)
  simp only [min_top_left,hQ] at hm hS
  have hTm (n : ℕ) : Measurable (Tn n) := by
    have hS := (Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU.1 hU.2.1 (-an n)).2
    exact hS.measurable.mono hS.measurableSpace_le le_rfl
  have hOL := Bridges.occupationClockExhaustion P U hU.2.1.1 q Tn (fun _ => ⊤) hTm hm hS
  obtain ⟨hPt,hBound⟩ := Bridges.translatedLowerAnalyticAssembly X δ b x q hδ hq W V hW hV p r hp hr
    an hAn hPos hnb
  exact Bridges.occupationDensityLimitLocal P U hU.2.1.1 (fun _ => ⊤) measurable_const Tn q
    (fun n y => downDensity W V δ (b+an n) r (x+an n) (y+an n))
    (fullDensity W V δ b p r x) hD hPt hBound hOL
