-- Prove2me | solution 1 for Formalism.IndefR.Fin.charComplete_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:34.063845+00:00
-- url     : https://prove2.me/submissions/fb188399-e842-4b13-9731-5627cc36dcae

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Theorems.hex_24.hex_3c.Thm_Formalism_IndefR_Fin_charCompleteB_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct ComplexConjugate Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution
    (ha : ∀ ψ : AddChar (AF D.host.F) ℂ, IsStdChar D ψ (-1) → ∀ (S T : HSp D) (x : WO S T),
      (∀ γ, ψ (symplO S T x (ratW T S γ)) = 1) → x ∈ ratL T S) : CharComplete D :=
  fun ψ hψ S T => ⟨ha ψ hψ S T, fun μ 𝓕 hμ h𝓕 φ hφc hφp hcoef =>
    charCompleteB_of S T hψ (ha ψ hψ S T) μ 𝓕 hμ h𝓕 φ hφc hφp hcoef⟩
end Formalism.IndefR.Fin
