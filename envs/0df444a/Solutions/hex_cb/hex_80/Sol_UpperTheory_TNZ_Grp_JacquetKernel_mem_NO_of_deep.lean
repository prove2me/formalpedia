-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.JacquetKernel.mem_NO_of_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T10:56:38.793488+00:00
-- url     : https://prove2.me/submissions/ac476099-fc54-43a8-9635-bbef323218a9

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_94.hex_4d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetKernel
import Theorems.hex_a3.hex_a8.Thm_UpperTheory_TNZ_Grp_JacquetKernel_mem_NO
import Theorems.hex_12.hex_79.Thm_UpperTheory_TNZ_Grp_JacquetKernel_intM_of_deep
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_a9.hex_19.Thm_GlobalTheory_StepData_mem_KO
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.JacquetKernel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
namespace UpperTheory.TNZ.Grp.JacquetKernel
theorem _root_.solution {D u : GL (Fin n) k} (hun : D * u * D⁻¹ ∈ unipRad k G.e)
    (h1 : ∀ i j, GlobalTheory.IwahoriInj.Deep 0 (((D * u * D⁻¹).val - 1) i j))
    (h2 : ∀ i j, GlobalTheory.IwahoriInj.Deep 0 (((D * u⁻¹ * D⁻¹).val - 1) i j)) : D * u * D⁻¹ ∈ G.NO := by
  refine (mem_NO G).2 ⟨hun, ?_⟩
  rw [GlobalTheory.StepData.mem_KO]
  have hinv : (D * u * D⁻¹)⁻¹ = D * u⁻¹ * D⁻¹ := by group
  exact ⟨intM_of_deep h1, by rw [hinv]; exact intM_of_deep h2⟩
end UpperTheory.TNZ.Grp.JacquetKernel
