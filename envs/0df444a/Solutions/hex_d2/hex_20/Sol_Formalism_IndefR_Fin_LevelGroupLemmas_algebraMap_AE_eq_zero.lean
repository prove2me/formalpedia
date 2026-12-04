-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.algebraMap_AE_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:45:39.77778+00:00
-- url     : https://prove2.me/submissions/f0eb4486-a7ed-4eff-9102-02151b9d8cf3

import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {a : AF D.host.F} (h : algebraMap (AF D.host.F) (AE D) a = 0) : a = 0 := by
  have hinj := Algebra.TensorProduct.includeLeft_injective (R := D.host.F) (S := D.host.F)
    (A := AF D.host.F) (B := D.host.E) (algebraMap D.host.F D.host.E).injective
  exact hinj (by rw [map_zero]; exact h)
end Formalism.IndefR.Fin.LevelGroupLemmas
