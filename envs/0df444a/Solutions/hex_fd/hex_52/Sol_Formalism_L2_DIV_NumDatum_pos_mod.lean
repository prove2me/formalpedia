-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.pos_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:23.536243+00:00
-- url     : https://prove2.me/submissions/12773073-93b3-49be-a6ea-5e43b79d70c7

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_22.hex_eb.Thm_Formalism_L2_DIV_NumDatum_pos_add
import Theorems.hex_b4.hex_03.Thm_Formalism_L2_DIV_NumDatum_pos_mul_period

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (p : ℕ) (z : RPl N.R) (e : ℕ) : N.pos p z (e % N.ordP p) = N.pos p z e := by
  conv_rhs => rw [← Nat.div_add_mod e (N.ordP p)]
  rw [← N.pos_add, N.pos_mul_period]
end Formalism.L2.DIV.NumDatum
