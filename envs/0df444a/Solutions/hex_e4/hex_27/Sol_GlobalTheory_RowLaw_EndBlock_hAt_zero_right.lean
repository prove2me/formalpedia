-- Prove2me | solution 1 for GlobalTheory.RowLaw.EndBlock.hAt_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T06:18:09.305008+00:00
-- url     : https://prove2.me/submissions/4eb3aad9-1335-48c5-954f-57d018e5f60c

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_67.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeAdjointEndPairElementaryBlock
import Theorems.hex_e5.hex_73.Thm_GlobalTheory_RowLaw_EndBlock_eq_zero_of_van
import Theorems.hex_15.hex_7e.Thm_GlobalTheory_RowLaw_EndBlock_cc_pair
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw GlobalTheory.RowVal ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.EndBlock
open MvPowerSeries
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} {κ : Type} [Fintype κ] (X : RawChart C d I κ)
namespace GlobalTheory.RowLaw.EndBlock
theorem _root_.solution (hh : ∀ e : Fin 2 × κ →₀ ℕ, (∀ s ∈ e.support, s.1 ≠ 1) → coeff e X.h = 0) {τ : Type}
    {a : κ → MvPowerSeries τ C} (ha : ∀ i, constantCoeff (a i) = 0) : hAt X a (fun _ => 0) = 0 := by
  refine eq_zero_of_van (Van.subst {s : Fin 2 × κ | s.1 = 1} (cc_pair ha (fun _ => map_zero _)) ?_ hh)
  intro s hs ν _
  have h1 : s.1 = 1 := hs
  rw [if_neg (by rw [h1]; decide), map_zero]
end GlobalTheory.RowLaw.EndBlock
