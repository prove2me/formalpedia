-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.trOp_kUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:34:13.080041+00:00
-- url     : https://prove2.me/submissions/3cde9063-43c7-4d0f-af36-bddcd5c3315c

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Theorems.hex_3d.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_trOp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
namespace ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
theorem _root_.solution (ε : Fin n → Bool) (F : Fin n → Fin n → Module.End ℂ V) (h : KUnit ε F) :
    KUnit ε (trOp F) := by
  intro a b hab x y
  rw [trOp_apply, trOp_apply]
  have h1 : y = eV V ((eV V).symm y) := ((eV V).apply_symm_apply y).symm
  have h2 : x = eV V ((eV V).symm x) := ((eV V).apply_symm_apply x).symm
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [(eV V).inner_map_map, (eV V).inner_map_map, h a b hab]
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
