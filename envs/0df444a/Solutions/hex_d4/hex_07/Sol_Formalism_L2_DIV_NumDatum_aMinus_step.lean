-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.aMinus_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:55:11.902741+00:00
-- url     : https://prove2.me/submissions/2541e819-544f-4586-bf1c-310f36b19446

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_ae.hex_a8.Thm_Formalism_L2_DIV_NumDatum_sigW_snd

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
theorem _root_.solution (j : ℕ) (z : RPl N.R) (c : ℕ) (hc : c + 1 < (N.R.sigW j).2) :
    N.aMinus j z c ≤ N.aMinus j z (c + 1) := by
  have hm : j + (c + 1) < N.R.m := by rw [N.sigW_snd] at hc; omega
  have hm' : j + c < N.R.m := by omega
  have ht : (0 : ℚ) ≤ N.R.t := Nat.cast_nonneg _
  unfold NumDatum.aMinus
  rw [dif_pos hm, dif_pos hm']
  have g1 := (N.hc z).gap_be ⟨j + c, hm'⟩
  have g2 : ((N.R.t : ℚ) + 3) / 2 ≤ (N.hc z).b ⟨j + (c + 1), hm⟩ - (N.hc z).e ⟨j + c, hm'⟩ :=
    (N.hc z).gap_eb ⟨j + c, hm'⟩ (by show j + c + 1 < N.R.m; omega)
  push_cast
  linarith
end Formalism.L2.DIV.NumDatum
