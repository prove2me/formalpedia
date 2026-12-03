-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_frFac_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:24:04.122934+00:00
-- url     : https://prove2.me/submissions/82bedc5a-afda-46e4-893f-ba8b6ad88687

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (a : Fin (D.R.rS + 1)) :
    frFac Z.δ p a = (((bt_T_unit Z p).unit⁻¹ ^ (D.R.rS - a.val) : (D.s.atP p).Epˣ) : (D.s.atP p).Ep) := by
  unfold frFac
  have e : (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (Z.δ p) * (D.s.atP p).ιE (uP p : D.host.E)) ^
      (D.R.rS - a.val) = (((bt_T_unit Z p).unit ^ (D.R.rS - a.val) : (D.s.atP p).Epˣ) : (D.s.atP p).Ep) := by
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec]; rfl
  rw [e, Ring.inverse_unit, inv_pow]
end Formalism.L2.SG.Pf.BBTie
