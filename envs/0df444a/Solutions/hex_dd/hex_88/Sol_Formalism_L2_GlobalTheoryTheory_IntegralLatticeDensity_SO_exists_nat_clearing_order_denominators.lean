-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO.exists_nat_clearing_order_denominators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:56.844735+00:00
-- url     : https://prove2.me/submissions/dfeca3fa-9ba5-4d69-a903-b09f2f64e05d

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Theorems.hex_90.hex_24.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_exists_int_clearing_order_denominators
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
theorem _root_.solution (D : D7) : ∃ k : ℕ, 0 < k ∧ ∀ a ∈ D.host.AA0, IsIntegral ℤ ((k : D.host.E) * a) := by
  obtain ⟨k, hk, h⟩ := FL.exists_int_clearing_order_denominators D
  refine ⟨k.natAbs, Int.natAbs_pos.2 hk, fun a ha => ?_⟩
  have h1 := h a ha
  rw [Nat.cast_natAbs]
  rcases abs_choice k with e | e <;> rw [e]
  · exact h1
  · push_cast; rw [neg_mul]; exact h1.neg
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO
