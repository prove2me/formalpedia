-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.Z0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:49:08.180245+00:00
-- url     : https://prove2.me/submissions/892022b9-2ac3-41c4-b18f-b7f945cfcbca

import Mathlib
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_21.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DualCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution {x : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (h : ZMod' X.B.I X.B.g x) : ZMod' X.B.I X.B.g (x - 0) := by
  rw [sub_zero]
  exact h
end Formalism.L2.SG.NormCut
