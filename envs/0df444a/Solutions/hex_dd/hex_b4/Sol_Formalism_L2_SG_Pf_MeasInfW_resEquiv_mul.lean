-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.resEquiv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:47:15.573144+00:00
-- url     : https://prove2.me/submissions/9f851954-f219-4200-bed0-21cf6a3248a9

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (E : I.Ginf ≃ₜ* H) (K : Subgroup H) (x y : K.comap E.toMulEquiv.toMonoidHom) :
    resEquiv I E K (x * y) = resEquiv I E K x * resEquiv I E K y :=
  Subtype.ext (map_mul E (x : I.Ginf) y)
end Formalism.L2.SG.Pf.MeasInfW
