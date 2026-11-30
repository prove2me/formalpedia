-- Prove2me | Theorems.hex_30.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_comp_perm
-- name    : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.tele_comp_perm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:54:50.532865+00:00
-- url     : https://prove2.me/theorems/30faa1f6-7bff-4e97-b8f9-d787ca47e1ab
-- title:
--   Arakelov Geometry: tele comp perm
-- statement:
--   The Arakelov Geometry construction uses the tele comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ATeleSt.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovGeometry/ATeleSt.lean#L136-L141

import Definitions.hex_55.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsBergDensity
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Asymptotics
open scoped ComplexOrder
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.tele_comp_perm {α : Type*} {n : ℕ} (F : Fin (n + 1) → α) (i : Fin (n + 1)) :
    F ∘ tele_perm i = Fin.snoc (F ∘ i.succAbove) (F i) := by sorry
