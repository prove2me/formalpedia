-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_mem_O_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:11:34.248149+00:00
-- url     : https://prove2.me/submissions/0511c40d-613f-4b8c-9676-4f458503c136

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution {S : Set (D.s.atP p).Ep} (hS : S ⊆ (Z.M p).L.O) {x : (D.s.atP p).Ep}
    (hx : x ∈ Submodule.span (Z.M p).L.O S) : x ∈ (Z.M p).L.O := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact Subring.zero_mem _
  | add y z _ _ hy hz => exact Subring.add_mem _ hy hz
  | smul o y _ hy => exact Subring.mul_mem _ o.2 hy
end Formalism.L2.SG.Pf.BBTie
