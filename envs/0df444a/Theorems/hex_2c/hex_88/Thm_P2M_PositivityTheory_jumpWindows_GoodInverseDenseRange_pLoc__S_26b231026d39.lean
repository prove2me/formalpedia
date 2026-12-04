-- Prove2me | Theorems.hex_2c.hex_88.Thm_P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pLoc__S_26b231026d39
-- name    : P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pLoc__S_26b231026d39
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:18.004046+00:00
-- url     : https://prove2.me/theorems/2c8820d2-d29b-56a3-9f19-fe0ec485c6c5
-- title:
--   P2 M Positivity Theory jump Windows Good Inverse Dense Range p Loc  S 26b231026d39: P2 M Positivity Theory jump Windows Good Inverse Dense Range p Loc  S 26b231026d39
-- statement:
--   The P2 M Positivity Theory jump Windows Good Inverse Dense Range p Loc  S 26b231026d39 construction uses the P2 M Positivity Theory jump Windows Good Inverse Dense Range p Loc  S 26b231026d39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L239-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/GoodInverseDenseRange.lean#L239-L241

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

theorem P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pLoc__S_26b231026d39 (S : Finset (Pl E)) (b : BS S) (w : Pl E) (hw : w ∈ S) :
    pLoc E w (pFin E (σS S b)) = b.1 ⟨w, hw⟩ := by sorry

alias «PositivityTheory».«jumpWindows».«GoodInverseDenseRange».«pLoc_σS» := P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_pLoc__S_26b231026d39
