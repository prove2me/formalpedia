-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Densx.tprod_mem_nnRealSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:11.363242+00:00
-- url     : https://prove2.me/submissions/599dc790-434a-44c2-88a6-7cb77b308166

import Definitions.hex_a1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SWMeasCAll
import Definitions.hex_8e.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_TprodMemNnRealSet
import Theorems.hex_c4.hex_ac.Thm_PositivityTheory_SiegelWeilFormula_Densx_isClosed_nnRealSet
import Theorems.hex_a6.hex_14.Thm_PositivityTheory_SiegelWeilFormula_Densx_one_mem_nnRealSet
import Theorems.hex_d4.hex_b3.Thm_PositivityTheory_SiegelWeilFormula_Densx_prod_mem_nnRealSet
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_96.hex_e2.Thm_GlobalTheory_LFun_Converges_hasProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open NumberField IsDedekindDomain Topology Filter
namespace PositivityTheory.SiegelWeilFormula.Densx
theorem _root_.solution {ι : Type} (f : ι → ℂ) (hf : ∀ i, f i ∈ nnRealSet) : ∏' i, f i ∈ nnRealSet := by
  by_cases h : Multipliable f
  · exact isClosed_nnRealSet.mem_of_tendsto h.hasProd (Eventually.of_forall fun s => prod_mem_nnRealSet s f hf)
  · rw [tprod_eq_one_of_not_multipliable h]
    exact one_mem_nnRealSet
end PositivityTheory.SiegelWeilFormula.Densx
