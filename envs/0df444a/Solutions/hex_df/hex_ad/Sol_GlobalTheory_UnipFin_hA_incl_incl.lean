-- Prove2me | solution 1 for GlobalTheory.UnipFin.hA_incl_incl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:49:21.566869+00:00
-- url     : https://prove2.me/submissions/42323bf1-8ace-4496-8fa2-e6be777dcf88

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_d5.hex_44.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeUnipRad
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsFlagUnipotentFiniteAdelesIffFrameUnipotentRadi
import Theorems.hex_dd.hex_9b.Thm_GlobalTheory_UnipFin_sigR_inclE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipFin
open Formalism.L2.SG.HidaSetting
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (p q : Fin I.n → I.E) :
    hA I (incl I p) (incl I q) =
      Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) (Formalism.UG.hform (starRingEnd I.E) I.J p q) := by
  simp only [hA, Formalism.UG.hform, incl, Matrix.map_apply, map_sum, map_mul, sigR_inclE]
