-- Prove2me | Theorems.hex_20.hex_eb.Thm_DiscreteGroups_sglob_LConvGenF_mul_mem_ball
-- name    : DiscreteGroups.sglob.LConvGenF.mul_mem_ball
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:24:14.306607+00:00
-- url     : https://prove2.me/theorems/20eb86d8-5827-54c7-9d57-1eec75f4261b
-- title:
--   LConv Gen F: mul mem ball
-- statement:
--   The LConv Gen F construction uses the mul mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulMemBall.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/MulMemBall.lean#L36-L38

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WhittakerFunctionalTorusValuationBound
import Definitions.hex_f8.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_MulMemBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem DiscreteGroups.sglob.LConvGenF.mul_mem_ball {s t : kˣ} {a b : k} (ha : a ∈ ball s) (hb : b ∈ ball t) : a * b ∈ ball (s * t) := by sorry
