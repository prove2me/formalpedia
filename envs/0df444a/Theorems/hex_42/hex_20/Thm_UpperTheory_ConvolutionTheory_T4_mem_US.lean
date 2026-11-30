-- Prove2me | Theorems.hex_42.hex_20.Thm_UpperTheory_ConvolutionTheory_T4_mem_US
-- name    : UpperTheory.ConvolutionTheory.T4.mem_US
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:54.154927+00:00
-- url     : https://prove2.me/theorems/422057ab-a1b3-4d83-aced-1f16d87e0e85
-- title:
--   T4: mem US
-- statement:
--   The T4 construction uses the mem US property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/SplitEquiv.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/SplitEquiv.lean#L19-L20

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology Filter UpperTheory.ConvolutionTheory.G
open scoped ENNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.T4
variable {V G Gi : Type} {Gv : V → Type} [Group G] [Group Gi] [∀ v, Group (Gv v)]

theorem UpperTheory.ConvolutionTheory.T4.mem_US {p : ∀ v, G →* Gv v} {K : ∀ v, Subgroup (Gv v)} {S : Finset V} {g : G} :
    g ∈ US p K S ↔ ∀ v ∉ S, p v g ∈ K v := by sorry
