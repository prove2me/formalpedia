-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kfour.coefData_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:59:13.464656+00:00
-- url     : https://prove2.me/submissions/fce49c1c-aaab-40c3-a094-964813ba4fdc

import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Definitions.hex_1f.hex_a7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_CountableRationalPointsDoubled
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Theorems.hex_2f.hex_3d.Thm_PositivityTheory_SiegelWeilFormula_kfour_isNMap_nbE
import Theorems.hex_37.hex_06.Thm_PositivityTheory_SiegelWeilFormula_kfour_nA_top
import Theorems.hex_ba.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_kfour_nF_cocompact
import Theorems.hex_9a.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_kfour_sigma_sigma_of_good
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact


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
theorem _root_.solution {B : Base F E} (hB : B.IsGood σ) {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) :
    ∃ nb lam 𝓖, CoefData (σ := σ) (Y := Y) b nb lam 𝓖 := by
  have hσ := sigma_sigma_of_good hB
  obtain ⟨hlc, hsc, ht2, hbo⟩ := nA_top hσ hb
  obtain ⟨K, hK, hc⟩ := nF_cocompact hσ hb
  obtain ⟨lam, 𝓖, hlam, h𝓖, h1⟩ :=
    (GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (nA σ Y b) (nF σ Y b) K hK hc).1
  exact ⟨nbE σ Y b, lam, 𝓖, isNMap_nbE hσ hb, hlam, h𝓖, h1⟩
end PositivityTheory.SiegelWeilFormula.kfour
