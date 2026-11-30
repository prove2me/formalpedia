-- Prove2me | Theorems.hex_37.hex_22.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_real_smul
-- name    : PositivityTheory.RgHe3.CasimirBoundOperators.re_inner_real_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:30:48.265211+00:00
-- url     : https://prove2.me/theorems/37221a8f-c0d4-5a4c-8241-0175b5440df1
-- title:
--   Casimir Bound Operators: re inner real smul
-- statement:
--   The Casimir Bound Operators construction uses the re inner real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L50-L51

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirBoundOperators
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem PositivityTheory.RgHe3.CasimirBoundOperators.re_inner_real_smul (r : ℝ) (v w : M) : (⟪(r : ℂ) • v, w⟫_ℂ).re = r * (⟪v, w⟫_ℂ).re := by sorry
