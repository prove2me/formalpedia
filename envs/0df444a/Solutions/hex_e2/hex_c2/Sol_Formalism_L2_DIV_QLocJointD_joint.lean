-- Prove2me | solution 1 for Formalism.L2.DIV.QLocJointD.joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:51:39.870334+00:00
-- url     : https://prove2.me/submissions/bd877a91-a2c8-404c-804b-36c409eeb473

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.DIV
open QLoc
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.DIV
namespace QLocJointD
theorem _root_.solution {B : PlacesOverCommonPrime D.host} {Tp : TupTied D C nch} {Z : DivX D} (h : QLocJointD B Tp Z) : QLocJoint Tp Z := by
  obtain ⟨T, Pv, hC, _⟩ := h
  exact ⟨T, Pv, hC⟩
end QLocJointD
end Formalism.L2.DIV
