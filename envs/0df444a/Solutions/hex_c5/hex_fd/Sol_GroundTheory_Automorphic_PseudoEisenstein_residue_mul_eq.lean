-- Prove2me | solution 1 for GroundTheory.Automorphic.PseudoEisenstein.residue_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:06.859259+00:00
-- url     : https://prove2.me/submissions/b98672c8-d71c-4281-b023-49d6a269e4cb

import Mathlib
import Definitions.hex_33.hex_69.Def_GroundTheory_GlobalFields_ComplexMultiplication_Residue
import Definitions.hex_5e.hex_cd.Def_GroundTheory_AutomorphicForms_GL2_InnerProductParamHolo
import Theorems.hex_94.hex_47.Thm_GroundTheory_Global_Elliptic_residue_eq_of_eventuallyEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.PseudoEisenstein
open GroundTheory.Global.Elliptic
namespace GroundTheory.Automorphic.PseudoEisenstein
theorem _root_.solution {Φ H u : ℂ → ℂ} {p c : ℂ} (hH : AnalyticAt ℂ H p) (hu : AnalyticAt ℂ u p)
    (hΦ : Φ =ᶠ[𝓝[≠] p] fun z => c * (z - p)⁻¹ + u z) :
    residue (fun z => H z * Φ z) p = H p * c := by
  have hd : AnalyticAt ℂ (dslope H p) p := by
    obtain ⟨pf, hpf⟩ := hH
    exact ⟨_, hpf.has_fpower_series_dslope_fslope⟩
  refine residue_eq_of_eventuallyEq (u := fun z => c * dslope H p z + H z * u z)
    ((analyticAt_const.mul hd).add (hH.mul hu)) ?_
  filter_upwards [hΦ, self_mem_nhdsWithin] with z hz hzp
  rw [hz, dslope_of_ne _ hzp, slope_def_field]
  have : z - p ≠ 0 := sub_ne_zero.2 hzp
  field_simp
  ring
end GroundTheory.Automorphic.PseudoEisenstein
