-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm.linAct_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:49:45.862085+00:00
-- url     : https://prove2.me/submissions/2629dc1d-5871-43e5-87a6-9e4e55c9115f

import Definitions.hex_67.hex_c3.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingAt
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_64.hex_5d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartAdd
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
open PartialDerivEval FirstUnitSeriesIntegrality MulLFrob LiftedCoordinateEvaluation MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
theorem _root_.solution (v : Fin dd → C) : linAct (pt C (n := 1) dd 0) v = v := by
  funext i
  unfold linAct
  rw [Finset.sum_eq_single i]
  · show coeff (Finsupp.single ((0 : Fin 1), i) 1) (X ((0 : Fin 1), i) : PS C 1 dd) * v i = v i
    rw [coeff_X, if_pos rfl, one_mul]
  · intro j _ hj
    show coeff (Finsupp.single ((0 : Fin 1), j) 1) (X ((0 : Fin 1), i) : PS C 1 dd) * v j = 0
    rw [coeff_X, if_neg, zero_mul]
    intro h
    apply hj
    have := (Finsupp.single_left_inj (one_ne_zero)).1 h
    exact (Prod.mk.inj this).2
  · intro h
    exact absurd (Finset.mem_univ i) h
end Formalism.L2.FormalSeriesBounds.SelfAdjointLinearTerm
