-- Prove2me | Theorems.hex_32.hex_35.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_bOp_apply
-- name    : PositivityTheory.RgHe3.CasimirBoundOperators.bOp_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:30:46.692883+00:00
-- url     : https://prove2.me/theorems/32354be0-f172-5400-8827-062b4755d8aa
-- title:
--   Casimir Bound Operators: b Op apply
-- statement:
--   The Casimir Bound Operators construction uses the b Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L42-L44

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

theorem PositivityTheory.RgHe3.CasimirBoundOperators.bOp_apply (Ω : Module.End ℂ M) (κ R : ℝ) (x : M) :
    bOp Ω κ R x = x + (((R ^ 2)⁻¹ : ℝ) : ℂ) • uOp Ω κ (uOp Ω κ x) := by sorry
