-- Prove2me | solution 1 for Formalism.L2.Th1.F2.lambda_conj_theta_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:06.979317+00:00
-- url     : https://prove2.me/submissions/d566e77e-72e1-4dbb-b67f-38e5527ca493

import Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
import Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
import Theorems.hex_48.hex_59.Thm_Formalism_L2_Th1_F2_lambda_conj_lattice_holds
import Theorems.hex_67.hex_19.Thm_Formalism_L2_Th1_F2_normPos
import Theorems.hex_93.hex_6c.Thm_Formalism_L2_Th1_F2_th0Ex
import Theorems.hex_9d.hex_12.Thm_Formalism_L2_Th1_F2_th0Uniq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open NumberField Polynomial
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
namespace Formalism.L2.Th1.F2
theorem _root_.solution : LamConjTheta := by
  intro D hU hC cc hcc δ hδ M _ hM ρ
  obtain ⟨h1, h2⟩ := lambda_conj_lattice_holds D hU hC cc hcc δ hδ M hM ρ
  have hd8 : D.host.d % 8 = 7 := by
    have := D.host.hyp.2.2.2.1
    omega
  obtain ⟨G, hG⟩ := th0Ex D.host.d _ hd8 h1 h2
  exact ⟨G, hG, fun G' hG' => th0Uniq D.host.d _ G' G h1 hG' hG, normPos D.host.d _ G h1 hG⟩
end Formalism.L2.Th1.F2
