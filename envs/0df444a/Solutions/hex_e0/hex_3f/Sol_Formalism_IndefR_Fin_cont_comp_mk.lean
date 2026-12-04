-- Prove2me | solution 1 for Formalism.IndefR.Fin.cont_comp_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:12.780316+00:00
-- url     : https://prove2.me/submissions/ac57abab-07c8-4aad-a67e-7649161e2c43

import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp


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
theorem _root_.solution (g : C(QO S T, ℂ)) : Continuous fun z : MO S T => g (z : QO S T) :=
  g.continuous.comp continuous_quotient_mk'
end Formalism.IndefR.Fin
