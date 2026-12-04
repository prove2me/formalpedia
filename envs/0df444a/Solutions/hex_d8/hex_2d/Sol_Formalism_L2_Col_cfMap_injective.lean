-- Prove2me | solution 1 for Formalism.L2.Col.cfMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:05:49.190746+00:00
-- url     : https://prove2.me/submissions/ffb0c8d5-6895-4809-94bb-93b2cb426310

import Mathlib
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
import Definitions.hex_8d.hex_81.Def_Formalism_LocalToGlobal_Columns_MaxSlopeOrthogonalNegLog
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Theorems.hex_bc.hex_6a.Thm_Formalism_L2_Col_coefficient_space_support
import Theorems.hex_d0.hex_37.Thm_Formalism_L2_Col_transpose_action_mem
import Theorems.hex_4a.hex_30.Thm_Formalism_L2_Col_transpose_action_inv_left
import Theorems.hex_75.hex_aa.Thm_Formalism_FrobeniusOrbits_ThickExists_coeff_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {K : Type} [Field K]
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) : Function.Injective (cfMap lam g) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : trAct g x.1 = 0 := by
    ext m
    rw [coeff_zero]
    by_contra h
    have hm := coefficient_space_support K lam (transpose_action_mem lam g x.2) m h
    exact h (congrFun hx ⟨m, hm⟩)
  apply Subtype.ext
  have := transpose_action_inv_left g x.1
  rw [h0, map_zero] at this
  exact this.symm
end Formalism.L2.Col
