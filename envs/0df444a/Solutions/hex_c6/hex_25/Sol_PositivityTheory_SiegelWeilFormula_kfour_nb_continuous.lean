-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kfour.nb_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:36:32.486337+00:00
-- url     : https://prove2.me/submissions/bcfb4d16-ffc5-4a45-a6aa-b87ca16bef4e

import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Theorems.hex_c0.hex_73.Thm_PositivityTheory_SiegelWeilFormula_kfour_nbE_eq
import Theorems.hex_2f.hex_3d.Thm_PositivityTheory_SiegelWeilFormula_kfour_isNMap_nbE
import Theorems.hex_d3.hex_7b.Thm_PositivityTheory_SiegelWeilFormula_kfour_nb_unique
import Theorems.hex_94.hex_a7.Thm_PositivityTheory_SiegelWeilFormula_kfour_continuous_nM
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.kfour
theorem _root_.solution {b : GL (Fin n ⊕ Fin n) E} (hσ : ∀ a, σ (σ a) = a) (hb : IsFrame2 σ Y b)
    {nb : nA σ Y b → G2 σ Y} (h : IsNMap b nb) : Continuous nb := by
  rw [nb_unique h (isNMap_nbE hσ hb), nbE_eq hσ hb]
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact (continuous_const.matrix_mul (continuous_nM.comp continuous_subtype_val)).matrix_mul continuous_const
  · exact (continuous_const.matrix_mul (continuous_nM.comp continuous_subtype_val.neg)).matrix_mul continuous_const
end PositivityTheory.SiegelWeilFormula.kfour
