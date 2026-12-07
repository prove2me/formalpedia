-- Prove2me | solution 2 for Formalism.L2.DIV.mem_kills
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:59.054243+00:00
-- url     : https://prove2.me/submissions/a5d96e01-d04b-4295-9c6e-30ddd1a886f9

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_23.hex_3c.Def_Formalism_QuotientMetricDivisors_RatHermLcvTwist
import Definitions.hex_c8.hex_cb.Def_Formalism_MirabolicMackeyTheory_StatementT
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Formalism.UG Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism Formalism.L2 Formalism.L2.DIV
theorem solution {G A : Type} [Group G] [CommGroup A] {H : Subgroup G} {ξ : G →* A} :
    ξ ∈ kills A H ↔ H ≤ ξ.ker := by 
  exact Iff.rfl
