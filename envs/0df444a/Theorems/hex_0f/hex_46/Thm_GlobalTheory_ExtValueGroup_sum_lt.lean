-- Prove2me | Theorems.hex_0f.hex_46.Thm_GlobalTheory_ExtValueGroup_sum_lt
-- name    : GlobalTheory.ExtValueGroup.sum_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:39:22.083413+00:00
-- url     : https://prove2.me/theorems/0f468be5-be06-58eb-ace7-848c62b33c97
-- title:
--   Ext Value Group: sum lt
-- statement:
--   The Ext Value Group construction uses the sum lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogAbsoluteValueRational.lean#L23-L32

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogAbsoluteValueRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.ExtValueGroup

theorem GlobalTheory.ExtValueGroup.sum_lt {K ι : Type} [Field K] (w : AbsoluteValue K ℝ)
    (hw : ∀ x y, w (x + y) ≤ max (w x) (w y)) (f : ι → K) (c : ℝ) (hc : 0 < c) (s : Finset ι)
    (h : ∀ j ∈ s, w (f j) < c) : w (∑ j ∈ s, f j) < c := by sorry
