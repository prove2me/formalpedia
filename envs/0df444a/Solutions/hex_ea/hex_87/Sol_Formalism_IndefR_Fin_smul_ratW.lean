-- Prove2me | solution 1 for Formalism.IndefR.Fin.smul_ratW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:46:28.257328+00:00
-- url     : https://prove2.me/submissions/8824b829-4beb-49c7-a417-ba0efe3bfc53

import Definitions.hex_d3.hex_d6.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharStd
import Definitions.hex_f4.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharCompl
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Topology Filter
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (S T : HSp D)
namespace Formalism.IndefR.Fin
theorem _root_.solution (r : D.host.F) (e : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    algebraMap D.host.F (AF D.host.F) r • ratW T S e = ratW T S (r • e) := by
  ext i j
  show algebraMap D.host.F (AF D.host.F) r • incA D (e i j) = incA D (r • e i j)
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, Algebra.smul_def r (e i j), map_mul]
  congr 1
  exact (Algebra.TensorProduct.includeRight.commutes r).symm
end Formalism.IndefR.Fin
