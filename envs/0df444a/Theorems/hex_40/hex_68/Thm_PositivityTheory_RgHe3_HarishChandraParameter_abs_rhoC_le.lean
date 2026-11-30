-- Prove2me | Theorems.hex_40.hex_68.Thm_PositivityTheory_RgHe3_HarishChandraParameter_abs_rhoC_le
-- name    : PositivityTheory.RgHe3.HarishChandraParameter.abs_rhoC_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:30:53.500264+00:00
-- url     : https://prove2.me/theorems/40688f69-fe7c-542b-bc28-ddfc7da1c0d3
-- title:
--   Harish Chandra Parameter: abs rho C le
-- statement:
--   The Harish Chandra Parameter construction uses the abs rho C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/HalfSumRootsIntegrality/HarishChandraParameterHolds.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/HalfSumRootsIntegrality/HarishChandraParameterHolds.lean#L17-L21

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_92.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_RhoEqRhoCAddRhoN
import Definitions.hex_b4.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_HalfSumRootsIntegrality_HarishChandraParameterHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.HarishChandraParameter
open ReciprocityTheory.ChartRestriction.DS

theorem PositivityTheory.RgHe3.HarishChandraParameter.abs_rhoC_le {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : |rhoC ε a| ≤ (n : ℝ) / 2 := by sorry
