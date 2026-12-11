-- Prove2me | Theorems.hex_0f.hex_f1.Thm_DiscreteGroups_T1_G_Dcy_integrable_sq
-- name    : DiscreteGroups.T1.G.Dcy.integrable_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:16:19.452273+00:00
-- url     : https://prove2.me/theorems/0ff1ab18-3442-54f7-8a62-95435bcf19b8
-- title:
--   Dcy: integrable sq
-- statement:
--   The Dcy construction uses the integrable sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenB.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenB.lean#L29-L40

import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Definitions.hex_05.hex_f2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenB
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem DiscreteGroups.T1.G.Dcy.integrable_sq (hn : 1 ≤ n) (D : Dom E n 0) {π : CuspSub E n} (hθ : ThetaFix π) {φ : Sm E n} (hφ : φ ∈ π.V)
    (G : ℝ → ℂ) (hG : Continuous G) (R : ℝ) (hGs : ∀ s, R < |s| → G s = 0) :
    Integrable (fun x : H E n 0 => ((‖φ.1 x.1‖ ^ 2 : ℝ) : ℂ) * G (ldet x)) D.ν := by sorry
