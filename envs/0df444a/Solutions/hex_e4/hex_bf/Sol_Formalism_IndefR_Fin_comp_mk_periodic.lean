-- Prove2me | solution 1 for Formalism.IndefR.Fin.comp_mk_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:31:07.802553+00:00
-- url     : https://prove2.me/submissions/b66ff43f-8f7b-4e58-9a77-c04250796e9e

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Theorems.hex_d4.hex_3f.Thm_Formalism_IndefR_Fin_ratW_neg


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
theorem _root_.solution (g : C(QO S T, ℂ)) (a : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (z : MO S T) :
    g ((ratW T S a + z : MO S T) : QO S T) = g (z : QO S T) := by
  congr 1
  rw [QuotientAddGroup.eq, show -(ratW T S a + z) + z = ratW T S (-a) by rw [ratW_neg]; abel]
  exact ⟨-a, rfl⟩
end Formalism.IndefR.Fin
