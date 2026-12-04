-- Prove2me | solution 1 for Formalism.L2.KerInert.JetIntegrality.jetsInt_of_goodB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:15.459848+00:00
-- url     : https://prove2.me/submissions/28d95a61-729b-4ace-b513-30dfee9cedbe

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_5b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ThirdClauseIntegralCombination
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Theorems.hex_3b.hex_92.Thm_Formalism_L2_KerInert_JetIntegrality_coef_comb
import Theorems.hex_6a.hex_12.Thm_Formalism_L2_KerInert_JetIntegrality_der_comb
import Theorems.hex_5c.hex_3c.Thm_Formalism_L2_KerInert_JetIntegrality_goodB_sum
import Theorems.hex_95.hex_bb.Thm_Formalism_L2_KerInert_JetIntegrality_goodB_der
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_Dl_cons
import Theorems.hex_d2.hex_30.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_jetsInt_iff
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetIntegrality
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7} {N N' r : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
namespace Formalism.L2.KerInert.JetIntegrality
theorem _root_.solution {Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E)} (hb : LocBasis D p Y b)
    {F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]} (hF : GoodB lam b F) : JetsInt D lam Y F := by
  rw [RestC.jetsInt_iff]
  intro l hl
  have key : GoodB lam b (RestC.Dl lam l F) := by
    induction l with
    | nil => exact hF
    | cons a t ih =>
      rw [RestC.Dl_cons]
      have ha : a ∈ Y := hl a (List.mem_cons_self ..)
      have ht := ih fun y hy => hl y (List.mem_cons_of_mem a hy)
      obtain ⟨α, hαI, hα⟩ := coef_comb lam hb ha
      rw [der_comb lam α hα]
      exact goodB_sum lam b _ α hαI _ fun i => goodB_der lam b ht i
  exact key []
end Formalism.L2.KerInert.JetIntegrality
