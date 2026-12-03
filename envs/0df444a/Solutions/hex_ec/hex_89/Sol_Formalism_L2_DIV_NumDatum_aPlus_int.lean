-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.aPlus_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:12:08.496259+00:00
-- url     : https://prove2.me/submissions/0c53fc18-2ca9-4bff-b881-f50f1c7d67d4

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_46.hex_75.Thm_Formalism_L2_DIV_NumDatum_eQ_int
import Theorems.hex_90.hex_95.Thm_Formalism_L2_DIV_NumDatum_sigPar_int
import Theorems.hex_f7.hex_f0.Thm_Formalism_BasicNotions_DV_eQ_int
import Theorems.hex_ef.hex_94.Thm_Formalism_BasicNotions_DV_sigPar_int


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
theorem _root_.solution (j : ℕ) (z : RPl N.R) (i : ℕ) : ∃ a : ℤ, N.aPlus j z i = a := by
  obtain ⟨s, hs⟩ := N.R.t_odd
  obtain ⟨a, ha⟩ := N.eQ_int j z
  obtain ⟨x, hx⟩ := N.sigPar_int z i
  have hk := N.R.m_add_three_le_k
  have hnV : (N.R.nV : ℚ) = N.R.k + N.R.m - 1 + N.R.t := by
    unfold Formalism.BasicNotions.Ranks.nV Formalism.BasicNotions.Ranks.r
    rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ N.R.k + N.R.m by omega)]
    push_cast
    ring
  refine ⟨x + a - ((N.R.k : ℤ) + s - 1 + j - i), ?_⟩
  unfold NumDatum.aPlus
  rw [hx, ha, hnV, hs]
  push_cast
  ring
end Formalism.L2.DIV.NumDatum
