-- Prove2me | Theorems.hex_34.hex_1f.Thm_P2M_PositivityTheory_CW_HilbertSchmidtSqEq__smul_seminorm_cont_e1e569c2bbd1
-- name    : P2M_PositivityTheory_CW_HilbertSchmidtSqEq__smul_seminorm_cont_e1e569c2bbd1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:01.90939+00:00
-- url     : https://prove2.me/theorems/341fd90d-1f96-561a-9b23-5ab794befd24
-- title:
--   P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  smul seminorm cont e1e569c2bbd1: P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  smul seminorm cont e1e569c2bbd1
-- statement:
--   The P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  smul seminorm cont e1e569c2bbd1 construction uses the P2 M Positivity Theory CW Hilbert Schmidt Sq Eq  smul seminorm cont e1e569c2bbd1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/EigenspacesOrthogonal.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/EigenspacesOrthogonal.lean#L15-L18

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_e3.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_EigenspacesOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open ReciprocityTheory.ChartRestriction.DS (actM casimirK)
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.HilbertSchmidtSqEq₂

theorem P2M_PositivityTheory_CW_HilbertSchmidtSqEq__smul_seminorm_cont_e1e569c2bbd1 {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] {q : Seminorm ℂ E}
    (hq : Continuous q) (c : NNReal) : Continuous (c • q) := by sorry

alias «PositivityTheory».«CW».«HilbertSchmidtSqEq₂».«smul_seminorm_cont» := P2M_PositivityTheory_CW_HilbertSchmidtSqEq__smul_seminorm_cont_e1e569c2bbd1
