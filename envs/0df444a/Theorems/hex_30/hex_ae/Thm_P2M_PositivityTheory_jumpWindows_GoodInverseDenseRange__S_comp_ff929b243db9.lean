-- Prove2me | Theorems.hex_30.hex_ae.Thm_P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange__S_comp_ff929b243db9
-- name    : P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange__S_comp_ff929b243db9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:53:05.148373+00:00
-- url     : https://prove2.me/theorems/30aea8bb-9412-5cfa-9a54-6ad609707fb8
-- title:
--   P2 M Positivity Theory jump Windows Good Inverse Dense Range  S comp ff929b243db9: P2 M Positivity Theory jump Windows Good Inverse Dense Range  S comp ff929b243db9
-- statement:
--   The P2 M Positivity Theory jump Windows Good Inverse Dense Range  S comp ff929b243db9 construction uses the P2 M Positivity Theory jump Windows Good Inverse Dense Range  S comp ff929b243db9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L137-L140

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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

theorem P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange__S_comp_ff929b243db9 (S : Finset (Pl E)) : (ρS S).comp (algebraMap E (Ad E)) = jS S := by sorry

alias «PositivityTheory».«jumpWindows».«GoodInverseDenseRange».«ρS_comp» := P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange__S_comp_ff929b243db9
