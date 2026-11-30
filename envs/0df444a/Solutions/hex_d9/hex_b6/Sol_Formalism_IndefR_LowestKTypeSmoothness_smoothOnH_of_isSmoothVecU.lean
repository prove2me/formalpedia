-- Prove2me | solution 1 for Formalism.IndefR.LowestKTypeSmoothness.smoothOnH_of_isSmoothVecU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:51:27.214166+00:00
-- url     : https://prove2.me/submissions/e6b4c0e5-fba7-46b9-98bb-33da61d3cd22

import Definitions.hex_30.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_PublishedAut
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.LowestKTypeSmoothness
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.LowestKTypeSmoothness
theorem _root_.solution {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (w : H)
    (h : ReciprocityTheory.ChartRestriction.DS.IsSmoothVecU ε σ w) :
    PI.UpqRep.SmoothOnH (PI.UpqRep.Jm ε) (fun g => σ g w) :=
  h
end Formalism.IndefR.LowestKTypeSmoothness
