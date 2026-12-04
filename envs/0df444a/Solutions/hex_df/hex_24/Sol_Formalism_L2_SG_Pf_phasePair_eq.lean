-- Prove2me | solution 1 for Formalism.L2.SG.Pf.phasePair_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:15:11.905536+00:00
-- url     : https://prove2.me/submissions/4a732bef-0f9f-4e5b-be4e-42b9623dae9a

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_96.hex_7b.Thm_Formalism_L2_SG_Pf_psiInf_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (g : ℕ) (L U : Matrix (Fin N) (Fin N) K) :
    phasePair g L U = (psiInf g (sgLo L + sgUp U))⁻¹ := by
  rw [phasePair, psiInf_add, mul_inv]
end Formalism.L2.SG.Pf
