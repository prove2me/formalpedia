-- Prove2me | solution 1 for PositivityTheory.KB.JoinReconstruction.lem_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:44:08.30638+00:00
-- url     : https://prove2.me/submissions/bb0e993f-589c-4722-b582-178d60df5fb4

import Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_Lemmas
import Definitions.hex_20.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IteratedHeckeBounds_LemBound
import Theorems.hex_d9.hex_7d.Thm_PositivityTheory_KB_JoinReconstruction_fr_comp_cont
import Theorems.hex_05.hex_d9.Thm_PositivityTheory_KB_JoinReconstruction_ofS_cont
import Theorems.hex_11.hex_92.Thm_PositivityTheory_KB_JoinReconstruction_recon


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.JoinReconstruction
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.JoinReconstruction
theorem _root_.solution {k : ℕ} (d : Dom L N) {ω₁ : Form (HS L N) (k + 1)} (h1 : ContinuousOn ω₁ (Pos L N)) :
    AEStronglyMeasurable (fun x => fr ω₁ (ofS L N x)) (d.μ.restrict d.D) := by
  obtain ⟨Ψ, hΨ⟩ := recon (ι := Fin (k + 1)) (Module.finBasis ℝ (HS L N))
  have hc : Continuous fun x => fun v : Fin (k + 1) → Fin (Module.finrank ℝ (HS L N)) =>
      fr ω₁ (ofS L N x) fun i => Module.finBasis ℝ (HS L N) (v i) :=
    continuous_pi fun v => (fr_comp_cont h1 _).comp ofS_cont
  have := Ψ.continuous.comp_aestronglyMeasurable (hc.aestronglyMeasurable (μ := d.μ.restrict d.D))
  simpa only [hΨ] using this
end PositivityTheory.KB.JoinReconstruction
