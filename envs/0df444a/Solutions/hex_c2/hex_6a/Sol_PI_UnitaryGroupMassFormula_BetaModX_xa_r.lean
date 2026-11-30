-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.xa_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:41.820649+00:00
-- url     : https://prove2.me/submissions/465b5ef0-710a-4aa0-ae08-2307271a0069

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_22.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_Skeleton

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution {T : E} (F : FlagG S r T) : F.Xa r = F.X := by
  unfold FlagG.Xa FlagG.X
  congr 1
  have : {i : Fin r | i.1 < r} = Set.univ := Set.eq_univ_of_forall (fun i => i.2)
  rw [this, Set.image_univ]
end PI.UnitaryGroupMassFormula.BetaModX
