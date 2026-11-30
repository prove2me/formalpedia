-- Prove2me | solution 1 for PositivityTheory.KB.MeanLatticeAction.mean_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:32:49.14654+00:00
-- url     : https://prove2.me/submissions/3d914523-3e83-46d1-b929-43d74562fcfe

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_a6.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MeanLatticeCounts_CountableLatS
import Theorems.hex_f0.hex_ed.Thm_PositivityTheory_KB_MeanLatticeAction_countable_latS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MeanLatticeAction
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.MeanLatticeAction
theorem _root_.solution (d : Dom L N) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Sp L N → E)
    (hf : ∀ (g : latS L N) (x : Sp L N), f ((g : Sp L N) * x) = f x) (s : Sp L N) :
    ∫ y in d.D, f (y * s) ∂d.μ = ∫ y in d.D, f y ∂d.μ := by
  haveI := d.haar
  haveI := d.right
  haveI : Countable (latS L N) := countable_latS
  have hmp : MeasurePreserving (fun y : Sp L N => y * s) d.μ d.μ := measurePreserving_mul_right d.μ s
  have hemb : MeasurableEmbedding (fun y : Sp L N => y * s) := measurableEmbedding_mulRight s
  have hD' : IsFundamentalDomain (latS L N) ((fun y : Sp L N => y * s) ⁻¹' d.D) d.μ :=
    d.fund.preimage_of_equiv hmp.quasiMeasurePreserving Function.bijective_id
      (fun g x => by simp [Subgroup.smul_def, mul_assoc])
  refine (d.fund.setIntegral_eq hD' (f := fun y => f (y * s)) ?_).trans
    (hmp.setIntegral_preimage_emb hemb f d.D)
  intro g x
  simp [Subgroup.smul_def, mul_assoc, hf]
end PositivityTheory.KB.MeanLatticeAction
