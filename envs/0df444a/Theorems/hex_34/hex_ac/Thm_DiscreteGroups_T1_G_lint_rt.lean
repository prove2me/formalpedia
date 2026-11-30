-- Prove2me | Theorems.hex_34.hex_ac.Thm_DiscreteGroups_T1_G_lint_rt
-- name    : DiscreteGroups.T1.G.lint_rt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:15:55.643813+00:00
-- url     : https://prove2.me/theorems/34aca993-94f5-41e6-a13f-b9e1a8d6eaf9
-- title:
--   G: lint rt
-- statement:
--   The G construction uses the lint rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiInvA.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiInvA.lean#L38-L50

import Definitions.hex_73.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelL2RowsColumns
import Definitions.hex_59.hex_d5.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory PositivityTheory.Rg.BcB.E1
open scoped ENNReal Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable (X : Ctx)

theorem DiscreteGroups.T1.G.lint_rt (hr : X.μ.IsMulRightInvariant) {g : X.G → ℝ≥0∞}
    (hinv : ∀ γ : X.Γ, ∀ y, g ((γ : X.G) * y) = g y) (z : X.G) :
    ∫⁻ x, g (x * z) ∂X.ν = ∫⁻ x, g x ∂X.ν := by sorry
