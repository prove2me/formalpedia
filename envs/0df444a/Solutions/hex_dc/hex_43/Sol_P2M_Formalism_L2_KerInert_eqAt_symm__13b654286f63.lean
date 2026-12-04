-- Prove2me | solution 1 for P2M_Formalism_L2_KerInert_eqAt_symm__13b654286f63
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:24.92449+00:00
-- url     : https://prove2.me/submissions/325d0375-e10a-4221-975b-6bb9b9951641

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_ac.hex_e3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_FinalEq
import Definitions.hex_3e.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntAsm
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution {D : D7} {p N : ℕ} {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    (h : EqAt D p L L₁) : EqAt D p L₁ L := by
  obtain ⟨s, hs, h1, h2⟩ := h
  exact ⟨s, hs, h2, h1⟩
end Formalism.L2.KerInert
