-- Prove2me | Theorems.hex_43.hex_58.Thm_DiscreteGroups_T1_G_lintegral_Tf
-- name    : DiscreteGroups.T1.G.lintegral_Tf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:33:42.545456+00:00
-- url     : https://prove2.me/theorems/43589e9b-27fa-557e-aa37-00db112514f5
-- title:
--   G: lintegral Tf
-- statement:
--   The G construction uses the lintegral Tf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L154-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiClosT.lean#L154-L169

import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Definitions.hex_71.hex_82.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosT
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] borelSpace_H
variable (D : Dom E n 0)

theorem DiscreteGroups.T1.G.lintegral_Tf (hn : 1 ≤ n) (u : ℝ → ℂ) (hu : Continuous u) (F : L2 (latticeGL E n) (muG D)) :
    ∫⁻ x, ‖Tf D u F x‖ₑ ^ (2 : ℝ) ∂D.ν =
      ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) * ∑' m : ℤ, ‖u (lg q.out + m * lg (splitCentre E n 1))‖ₑ ^ (2 : ℝ)
        ∂quotMeasure (latticeGL E n) (muG D) := by sorry
