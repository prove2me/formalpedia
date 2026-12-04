-- Prove2me | solution 1 for GlobalTheory.GxConj.fam_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:33:06.793979+00:00
-- url     : https://prove2.me/submissions/d790a410-ceff-4e3c-b7af-cb5e5532bd5e

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ComplexConjugate ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
noncomputable section
open GlobalTheory GlobalTheory.GxConj
variable {r n : ℕ}
namespace GlobalTheory.GxConj
theorem _root_.solution (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (a : Fin r) : fam e z a.castSucc = e a :=
  Fin.snoc_castSucc (α := fun _ => Fin n → ℂ) z e a
end GlobalTheory.GxConj
