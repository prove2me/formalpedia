-- Prove2me | solution 1 for RefractedLevy2010.Bridges.actualTranslatedScaleNumerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:22:05.541597+00:00
-- url     : https://prove2.me/submissions/9a42b744-3127-46b7-bd09-c78aad3f135f

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_fd.hex_49.Thm_RefractedLevy2010_Bridges_tiltedScaleMonotone
import Theorems.hex_62.hex_a1.Thm_RefractedLevy2010_Bridges_tiltedScalePositiveLimit
import Theorems.hex_55.hex_82.Thm_RefractedLevy2010_Bridges_translatedTiltQuotient
import Theorems.hex_8f.hex_7b.Thm_RefractedLevy2010_Bridges_translatedScaleNumeratorLimit
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q p : ℝ) (hδ : Standing X δ) (hq : 0 < q) (hp : IsRoot X.ψ q p)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (an : ℕ → ℝ) (hAn : Tendsto an atTop atTop) (hPos : ∀ n, 0 < an n)
    (hNB : ∀ n, 0 ≤ an n+b) :
    ∀ x : ℝ, Tendsto (fun n => w W V δ (b+an n) (x+an n) 0/W (an n)) atTop
      (𝓝 (h V δ b p x)) := by
  have hXno : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  have hPosW (n : ℕ) := Bridges.scalePositiveOnInterior X hXno q hq.le W hW _ (hPos n)
  have hMon := (Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1).2.1
  have hMW := Bridges.tiltedScaleMonotone X hXno q hq.le p hp W hW
  obtain ⟨C,hC,hLim,hMax⟩ := Bridges.tiltedScalePositiveLimit X hXno q hq p hp W hW hMW
  obtain ⟨hPt,hU,_⟩ := Bridges.translatedTiltQuotient W p C hC hMon hLim hMW hMax an hAn hPosW
  obtain ⟨Y,_,hσ,hν,hψ,hd⟩ := Bridges.subtractDeterministicDrift X δ
  have hYno : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hB : X.BoundedVariation := by simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have ht : 0 < Y.drift := by rw [hd]; exact sub_pos.mpr (hδ.2 hB)
    exact ht.not_ge H.2
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  intro x
  exact Bridges.translatedScaleNumeratorLimit W V δ b x p an hPosW hMon
    (fun h n => Bridges.scaleAbsolutelyContinuous X hXno q hq.le W hW _ _ (hNB n) (by linarith))
    hV.1 (fun H => Bridges.scaleAbsolutelyContinuous Y hYno q hq.le V hVY _ _ le_rfl (sub_nonneg.mpr H))
    hPt (hU b x)
