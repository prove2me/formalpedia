-- Prove2me | solution 1 for Auto.aux_memW0_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:49:50.762425+00:00
-- url     : https://prove2.me/submissions/bc67ad6c-d910-47b6-945f-c91fcd3e311c

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_c7.hex_83.Thm_Auto_aux_norm_le_wienerEnvelope_of_mem_closedBall
public import Theorems.hex_3c.hex_35.Thm_Auto_aux_wienerEnvelope_nonneg
public import Theorems.hex_80.hex_87.Thm_Auto_continuous_wienerEnvelope


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f : E → ℂ} (hf : MemW0 f) :
    MemW0 (fun x => (f x).re) := by
  let hcont : Continuous (fun x => (f x).re) := Complex.continuous_re.comp hf.1
  refine ⟨hcont, ?_⟩
  refine hf.2.mono_nonneg (continuous_wienerEnvelope hcont 1).aestronglyMeasurable
    (ae_of_all _ fun x => aux_wienerEnvelope_nonneg hcont (by norm_num) x)
    (ae_of_all _ fun x => ?_)
  unfold wienerEnvelope
  apply csSup_le ((Metric.nonempty_closedBall.mpr (by norm_num : (0 : ℝ) ≤ 1)).image _)
  rintro _ ⟨z, hz, rfl⟩
  change ‖(f (x + z)).re‖ ≤ sSup ((fun w : E => ‖f (x + w)‖) '' closedBall 0 1)
  calc
    ‖(f (x + z)).re‖ ≤ ‖f (x + z)‖ := by
      rw [Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    _ ≤ sSup ((fun w : E => ‖f (x + w)‖) '' closedBall 0 1) :=
      aux_norm_le_wienerEnvelope_of_mem_closedBall hf.1 (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
end Auto
