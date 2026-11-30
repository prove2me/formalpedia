-- Prove2me | Theorems.hex_1f.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_GGC_Gy_apply
-- name    : ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.GGC.Gy_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:35:37.500916+00:00
-- url     : https://prove2.me/theorems/1f1c643e-6659-46dd-b8f8-5e662225f47a
-- title:
--   GGC: Gy apply
-- statement:
--   The GGC construction uses the Gy apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/WickVanishing/GGConnA.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/WickVanishing/GGConnA.lean#L80-L83

import Mathlib
import Definitions.hex_e7.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConnA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.GGC
open Matrix
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {r : ℕ} (p0 : ℕ)
variable {p0}

theorem ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.GGC.Gy_apply (y : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) :
    Gy p0 y a b = ∑ k, y k a * sv p0 k * conj (y k b) := by sorry
