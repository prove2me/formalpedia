-- Prove2me | solution 1 for GlobalTheory.ActionLimit.low_ev_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:41:42.469049+00:00
-- url     : https://prove2.me/submissions/1d9b0ab5-0b37-4c3e-a238-655e0c0a891c

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_39.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ActionConvergesLadicCauchyAndStar
import Theorems.hex_ac.hex_21.Thm_GlobalTheory_ActionLimit_low_subst_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ActionLimit
open MvPowerSeries GlobalTheory.GaugeAdjoint
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
omit [CharZero C]
namespace GlobalTheory.ActionLimit
theorem _root_.solution {D m n : ℕ} {w c : ℝ} {x y : Fin m → Pt C n dd} {f : PS C m dd}
    (hx : ∀ j i, constantCoeff (x j i) = 0) (hy : ∀ j i, constantCoeff (y j i) = 0)
    (h : ∀ j i, Cong V D w (x j i) (y j i)) (hf : Low V D c f) :
    Low V D (c + w) (ev x f - ev y f) :=
  low_subst_sub (a := fun p : Fin m × Fin dd => x p.1 p.2) (b := fun p : Fin m × Fin dd => y p.1 p.2)
    (fun s => hx s.1 s.2) (fun s => hy s.1 s.2) (fun s => h s.1 s.2) hf
end GlobalTheory.ActionLimit
