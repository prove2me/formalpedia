-- Prove2me | solution 1 for PositivityTheory.RgJS.PrimeSumConvergence.not_summable_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:38:09.687159+00:00
-- url     : https://prove2.me/submissions/463fbb2a-bebd-4ffb-be2d-3f384b01f2a6

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_39.hex_01.Def_GroundTheory_GlobalFields_TateThesis_PrimeZetaPole
import Definitions.hex_96.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_PrimeNonSummability_PrimeSumConvergesAndDiverges
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_4d.hex_71.Thm_GroundTheory_Global_one_le_absNorm
import Theorems.hex_3e.hex_16.Thm_GroundTheory_Global_summable_absNorm_rpow_neg
import Theorems.hex_1c.hex_7f.Thm_GroundTheory_Global_tendsto_primeIdealZetaSum_univ_atTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.PrimeSumConvergence
variable {E : Type} [Field E] [NumberField E]
namespace PositivityTheory.RgJS.PrimeSumConvergence
theorem _root_.solution : ¬ Summable fun w : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm w.asIdeal : ℝ)⁻¹ := by
  intro h
  have ht := GroundTheory.Global.tendsto_primeIdealZetaSum_univ_atTop E
  set C : ℝ := ∑' w : (Set.univ : Set (HeightOneSpectrum (𝓞 E))), (Ideal.absNorm w.1.asIdeal : ℝ)⁻¹ with hC
  have hb : ∀ s : ℝ, 1 < s → (Set.univ : Set (HeightOneSpectrum (𝓞 E))).primeIdealZetaSum s ≤ C := by
    intro s hs
    rw [Set.primeIdealZetaSum_def]
    refine Summable.tsum_le_tsum (fun w => ?_)
      ((GroundTheory.Global.summable_absNorm_rpow_neg (L := E) hs).subtype _) (h.subtype _)
    have h1 : (1 : ℝ) ≤ Ideal.absNorm w.1.asIdeal := by exact_mod_cast GroundTheory.Global.one_le_absNorm w.1
    show (Ideal.absNorm w.1.asIdeal : ℝ) ^ (-s) ≤ (Ideal.absNorm w.1.asIdeal : ℝ)⁻¹
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  obtain ⟨s, hlt, hs⟩ := ((ht.eventually (eventually_gt_atTop C)).and self_mem_nhdsWithin).exists
  exact absurd (hb s hs) (not_le.2 hlt)
end PositivityTheory.RgJS.PrimeSumConvergence
