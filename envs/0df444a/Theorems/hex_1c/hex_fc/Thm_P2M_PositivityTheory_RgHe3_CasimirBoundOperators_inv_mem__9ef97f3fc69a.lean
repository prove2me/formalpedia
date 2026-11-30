-- Prove2me | Theorems.hex_1c.hex_fc.Thm_P2M_PositivityTheory_RgHe3_CasimirBoundOperators_inv_mem__9ef97f3fc69a
-- name    : P2M_PositivityTheory_RgHe3_CasimirBoundOperators_inv_mem__9ef97f3fc69a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:30:50.763223+00:00
-- url     : https://prove2.me/theorems/1cfc515f-2715-57a9-96a5-23a804c9ed72
-- title:
--   P2 M Positivity Theory Rg He3 Casimir Bound Operators inv mem  9ef97f3fc69a: P2 M Positivity Theory Rg He3 Casimir Bound Operators inv mem  9ef97f3fc69a
-- statement:
--   The P2 M Positivity Theory Rg He3 Casimir Bound Operators inv mem  9ef97f3fc69a construction uses the P2 M Positivity Theory Rg He3 Casimir Bound Operators inv mem  9ef97f3fc69a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L115-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RealInnerProducts/CasimirBoundOfInputs.lean#L115-L128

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
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_PositivityTheory_RgHe3_CasimirBoundOperators_inv_mem__9ef97f3fc69a {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) : g⁻¹ ∈ UJset ε := by sorry

alias «PositivityTheory».«RgHe3».«CasimirBoundOperators».«inv_mem'» := P2M_PositivityTheory_RgHe3_CasimirBoundOperators_inv_mem__9ef97f3fc69a
