-- Prove2me | solution 1 for Formalism.L2.DIV.example_prime_three_signal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:22:55.552547+00:00
-- url     : https://prove2.me/submissions/f5dffdda-614f-4c41-aedb-5aff2393c44d

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Theorems.hex_51.hex_aa.Thm_Formalism_L2_DIV_hostEx_psQ
import Theorems.hex_40.hex_1e.Thm_Formalism_BasicNotions_Host_psAt_prime
import Theorems.hex_f2.hex_69.Thm_Formalism_HC_HostRaw_PsQ_psAt_prime
import Theorems.hex_4c.hex_07.Thm_P2M_Formalism_BasicNotions_primeClass_eq_signal_iff__5183e8dacdc7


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
open Formalism.MainNotions.G
namespace Formalism.L2.DIV
theorem _root_.solution : numEx.cls 3 = PrimeClass.signal := by
  have h1 : jacobiSym (-((7 : ℕ) : ℤ)) 3 = -1 := by norm_num
  have h2 : jacobiSym (-((11 : ℕ) : ℤ)) 3 = 1 := by norm_num
  have hN : ¬ 3 ∣ hostEx.condN := by
    show ¬ 3 ∣ 16 * 11 * 7
    norm_num
  refine (primeClass_eq_signal_iff' (H := hostEx.toHostRaw) Nat.prime_three).2 ⟨hN, h1, ?_⟩
  rw [hostEx_psQ.psAt_prime Nat.prime_three hN]
  exact h2
end Formalism.L2.DIV
