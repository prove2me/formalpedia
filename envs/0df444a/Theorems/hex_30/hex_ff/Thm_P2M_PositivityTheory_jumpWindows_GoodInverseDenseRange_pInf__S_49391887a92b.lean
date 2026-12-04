-- Prove2me | Theorems.hex_30.hex_ff.Thm_P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pInf__S_49391887a92b
-- name    : P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pInf__S_49391887a92b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:53:09.098769+00:00
-- url     : https://prove2.me/theorems/30ff2f47-7c54-5e83-b0f6-2618aacf1406
-- title:
--   P2 M Positivity Theory jump Windows Good Inverse Dense Range p Inf  S 49391887a92b: P2 M Positivity Theory jump Windows Good Inverse Dense Range p Inf  S 49391887a92b
-- statement:
--   The P2 M Positivity Theory jump Windows Good Inverse Dense Range p Inf  S 49391887a92b construction uses the P2 M Positivity Theory jump Windows Good Inverse Dense Range p Inf  S 49391887a92b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L236-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L236-L237

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pInf__S_49391887a92b (S : Finset (Pl E)) (b : BS S) : pInf E (σS S b) = b.2 := by sorry

alias «PositivityTheory».«jumpWindows».«GoodInverseDenseRange».«pInf_σS» := P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pInf__S_49391887a92b
