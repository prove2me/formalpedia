-- Prove2me | solution 1 for Formalism.L2.SG.GramJoint.gramDetFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:22:20.104317+00:00
-- url     : https://prove2.me/submissions/08ce44d6-f74d-43bb-b479-e833537345f6

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Theorems.hex_e2.hex_40.Thm_Formalism_L2_SG_GramJoint_gflag_eq_gmat
import Theorems.hex_81.hex_bf.Thm_Formalism_L2_SG_GramJoint_leadMinorE_self
import Theorems.hex_35.hex_f3.Thm_Formalism_L2_SG_GramJoint_leadMinorE_castSucc
import Theorems.hex_a2.hex_fc.Thm_Formalism_L2_SG_GramJoint_gramBlocks
import Theorems.hex_53.hex_b7.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_gramDetGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GramJoint
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S
namespace Formalism.L2.SG.GramJoint
theorem _root_.solution : GramDetFlag := by
  intro E _ _ _ S r T T' F F'
  rw [gramBlocks E S r T T' F F']
  have h := Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.gramDetGen E r (Zhat F F')ᴴ (Zhat F F') T T'
  unfold TF
  rw [h, Matrix.det_conjTranspose, ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose,
    gflag_eq_gmat]
  unfold Gmat
  rw [leadMinorE_self, leadMinorE_castSucc]
  ring
end Formalism.L2.SG.GramJoint
