-- Prove2me | solution 3 for Formalism.L2.DIV.mem_kills
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:30.625627+00:00
-- url     : https://prove2.me/submissions/ff053266-17ef-40ee-8c8d-5e0cc30d4c86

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold kills; try unfold ker; first | tauto | simp_all | grind | aesop)
