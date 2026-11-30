-- Prove2me | solution 1 for GlobalTheory.UnipUnimod.haar_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:56:49.388054+00:00
-- url     : https://prove2.me/submissions/b5320c1b-ffa6-42ad-bab8-5a60d878c5f2

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_4e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SymmetricMeasureL2NormEqResolutionL2
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_70.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalInterConjugateClosedUnimodular
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_UnipUnimod_cont_lmul
import Theorems.hex_9b.hex_18.Thm_GlobalTheory_UnipUnimod_rmul_rmul
import Theorems.hex_13.hex_e4.Thm_GlobalTheory_UnipUnimod_rmul_one
import Theorems.hex_dd.hex_d5.Thm_GlobalTheory_SgInf_continuous_rmulM
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.SnMass Metric
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.UnipUnimod
variable {k r : ℕ}
namespace GlobalTheory.UnipUnimod
theorem _root_.solution {S : Set (Mat k r)} (hS : IsClosedSub k r S) {μ : Measure (Mt k r)} (hμ : IsHaarOn S μ)
    {g : Mat k r} (hg : g ∈ S) : IsHaarOn S (μ.map (rmulM g)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hμ
  have hu := isUnit_det_of_mem_GG (hS.1 hg)
  have hm := (continuous_rmulM (k := k) (r := r) g).measurable
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · refine SigmaFinite.of_map _ (continuous_rmulM g⁻¹).measurable.aemeasurable ?_
    rwa [rmul_rmul, Matrix.mul_nonsing_inv _ hu, rmul_one]
  · exact fun h0 => h2 ((Measure.map_eq_zero_iff hm.aemeasurable).1 h0)
  · have hc : IsClosed {x : Mt k r | Matrix.of x ∈ S} := hS.2.1
    rw [← ae_iff]
    refine (ae_map_iff hm.aemeasurable hc.measurableSet).2 ?_
    have hae : ∀ᵐ x ∂μ, Matrix.of x ∈ S := by rw [ae_iff]; exact h3
    filter_upwards [hae] with x hx using hS.2.2.2.1 _ hx _ hg
  · conv_rhs => rw [← h4 s hs]
    rw [Measure.map_map (cont_lmul _).measurable hm, Measure.map_map hm (cont_lmul _).measurable]
    congr 1
    funext x
    exact (Matrix.mul_assoc s (Matrix.of x) g).symm
end GlobalTheory.UnipUnimod
