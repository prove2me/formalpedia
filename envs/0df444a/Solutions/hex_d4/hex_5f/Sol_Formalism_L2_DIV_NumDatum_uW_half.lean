-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.uW_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:37.529817+00:00
-- url     : https://prove2.me/submissions/c106cc94-0905-4aa1-9e7d-76e8c250d5d1

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas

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
theorem _root_.solution (δ : Code N) (z : RPl N.R) (i : Fin N.R.k) : ∃ a : ℤ, N.uW δ z i = a + 1 / 2 := by
  unfold NumDatum.uW
  split_ifs with h h'
  · obtain ⟨x, hx⟩ := (N.hc z).v_int ⟨i.1 - 1, by omega⟩
    exact ⟨x - 1 - N.Del, by rw [hx]; push_cast; ring⟩
  · obtain ⟨x, hx⟩ := (N.hc z).v_int ⟨i.1 - 1, by omega⟩
    exact ⟨x - 1, by rw [hx]; push_cast; ring⟩
  · exact (N.hc z).u_half i
end Formalism.L2.DIV.NumDatum
