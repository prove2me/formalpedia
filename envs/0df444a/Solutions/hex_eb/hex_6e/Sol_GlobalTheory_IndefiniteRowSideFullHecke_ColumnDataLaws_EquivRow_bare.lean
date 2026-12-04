-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws.EquivRow.bare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:28:56.507067+00:00
-- url     : https://prove2.me/submissions/50bdda65-027a-4de8-b449-37407b5cdc7c

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_1b.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ColumnDataLaws
import Theorems.hex_55.hex_a6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ColumnDataLaws_RowDat_EquivFrameAt_equivAt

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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
namespace EquivRow
theorem _root_.solution (h : EquivRow) : EquivRowBare :=
  fun D G _ _ Pl0 T0 A Ks _ _ _ R F T i Y hY => (h D G Pl0 T0 A Ks R F T i Y hY).equivAt
end EquivRow
end GlobalTheory.IndefiniteRowSideFullHecke.ColumnDataLaws
