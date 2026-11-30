-- Prove2me | Theorems.hex_3b.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_adj_unip
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.adj_unip
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:56:46.965057+00:00
-- url     : https://prove2.me/theorems/3b2ea65d-7e26-587a-b730-ed84ef678e59
-- title:
--   MG: adj unip
-- statement:
--   The MG construction uses the adj unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ModelGamA.lean#L53-L59

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.adj_unip (i j : Fin r) (hji : j < i) (s : ℂ) : adjugate (1 + Eij i j s) = 1 - Eij i j s := by sorry
