-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:52:15.991925+00:00
-- url     : https://prove2.me/submissions/244be408-29e5-4c52-97d7-2779b1c3c6f2

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt
import Theorems.hex_71.hex_f8.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_map_res
import Theorems.hex_b5.hex_f3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_LTB_map_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
theorem _root_.solution {x₀ : O} (hx : x₀ ∈ IsLocalRing.maximalIdeal O) (p : O⟦X⟧) :
    ∃ c : O, ∃ q : O⟦X⟧, p = (X - C x₀) * q + C c := by
  have hord : PowerSeries.map (IsLocalRing.residue O) (X - C x₀) ≠ 0 := by
    rw [map_res hx]; exact PowerSeries.X_ne_zero
  obtain ⟨q, r, hqr⟩ := PowerSeries.exists_isWeierstrassDivision (f := p) (g := X - C x₀) hord
  have hdeg := hqr.1
  first
  | rw [map_mk hx, PowerSeries.order_X] at hdeg
  | rw [map_res hx, PowerSeries.order_X] at hdeg
  simp at hdeg
  have hrc : (r : O⟦X⟧) = C (r.coeff 0) := by
    first
    | (have hr0 : r.degree ≤ 0 := by
          first
          | exact Nat.WithBot.lt_one_iff_le_zero.1 hdeg
          | exact Order.le_of_lt_succ hdeg
       conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hr0]
       exact Polynomial.coe_C _)
    | (ext n
       rcases n with _ | n
       · simp
       · rw [Polynomial.coeff_coe, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
         exact Polynomial.coeff_eq_zero_of_degree_lt
           (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))))
  refine ⟨r.coeff 0, q, ?_⟩
  rw [← hrc]
  exact hqr.2
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
