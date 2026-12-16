-- Prove2me | solution 1 for Formalism.L2.KerInert.SecondKernelSharpWeights.sharp_forms_at_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:47.208463+00:00
-- url     : https://prove2.me/submissions/25fc098f-27f0-4599-b9ea-e039b96ab21c

import Definitions.hex_e8.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSharp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_cd.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelSharpWeights
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_56.hex_c2.Thm_Formalism_L2_Ker_forms_sharp_description


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SecondKernelSharpWeights
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances
namespace Formalism.L2.KerInert.SecondKernelSharpWeights
theorem _root_.solution : FormsSharpAtOf := by
  intro hSP D L hT Gi Gl Kc0 Dx cX ex t u μ j hj hV x
  have h : ∀ c : (D.chTw u μ).cls j, ∃ Q ∈ WtPol ℂ (nuT D u j),
      (D.chTw u μ).sharp j ((ex.tw.fm u μ).emb j x c) = frPoly (t.O u μ) j Q :=
    fun c => forms_sharp_description hSP D u (D.chTw u μ) (t.O u μ) j hj (nuT D u j) _ (hV x c)
  choose Q hQ hE using h
  exact ⟨Q, hQ, hE⟩
end Formalism.L2.KerInert.SecondKernelSharpWeights
