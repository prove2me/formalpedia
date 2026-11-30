-- Prove2me | solution 1 for Formalism.IndefR.Fin.U1.continuous_mkU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:51:04.792596+00:00
-- url     : https://prove2.me/submissions/a7e89086-77b4-4d70-995e-ad65f23a3ad6

import Definitions.hex_57.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LinIndepOneDelta
import Definitions.hex_2f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ContinuousCoB
import Theorems.hex_f8.hex_f0.Thm_Formalism_IndefR_Fin_U1_continuous_pt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.InjectiveDecompositionAction NumberField IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.U1
variable {D : D7}
variable (δ : D.host.E) (hδ : D.sp.cm.sig δ = -δ) (hδ0 : δ ≠ 0) (Δ : D.host.F)
  (hΔ : algebraMap D.host.F D.host.E Δ = δ * δ)
namespace Formalism.IndefR.Fin.U1
theorem _root_.solution :
    Continuous fun p : Con D Δ => (mkU δ hδ Δ hΔ (a := p.1.1) (b := p.1.2) p.2 : FirstPropositionFrame D) := by
  refine Continuous.subtype_mk (Units.continuous_iff.mpr ⟨?_, ?_⟩) _
  · exact (continuous_pt δ).comp continuous_subtype_val
  · exact (continuous_pt δ).comp ((continuous_fst.prodMk continuous_snd.neg).comp continuous_subtype_val)
end Formalism.IndefR.Fin.U1
