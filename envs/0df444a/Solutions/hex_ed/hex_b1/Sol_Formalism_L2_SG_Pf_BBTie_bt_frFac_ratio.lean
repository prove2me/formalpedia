-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_frFac_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:12:39.244585+00:00
-- url     : https://prove2.me/submissions/9533e7c3-6d1f-4f0b-8985-6374ebd8b9e4

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_f6.hex_89.Thm_Formalism_L2_SG_Pf_BBTie_bt_frFac_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (c b : Fin (D.R.rS + 1)) (h : c ≤ b) :
    frFac Z.δ p b = frFac Z.δ p c * btT Z p ^ (b.val - c.val) := by
  rw [bt_frFac_eq, bt_frFac_eq]
  set U := (bt_T_unit Z p).unit
  have hU : (U : (D.s.atP p).Ep) = btT Z p := IsUnit.unit_spec _
  rw [← hU, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  have hb := b.isLt
  have hcb : c.val ≤ b.val := h
  have e1 : D.R.rS - c.val = (D.R.rS - b.val) + (b.val - c.val) := by omega
  rw [e1, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
end Formalism.L2.SG.Pf.BBTie
