-- Prove2me | solution 1 for Formalism.IndefR.Fin.psi_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:27:25.343698+00:00
-- url     : https://prove2.me/submissions/511b8abb-19b4-4533-92a4-80c5df593cc0

import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_3f.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IntegrableOnOfPeriodic
import Theorems.hex_7b.hex_92.Thm_Formalism_IndefR_Fin_symplO_rat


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
  IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Fin
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) (S T : HSp D) (a b : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    ψ (symplO S T (ratW T S a) (ratW T S b)) = 1 := by
  obtain ⟨q, hq⟩ := symplO_rat (S := S) (T := T) a b
  rw [hq]
  exact hψ.1.2.2.1 q
end Formalism.IndefR.Fin
