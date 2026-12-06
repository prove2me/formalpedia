-- Prove2me | Theorems.hex_2d.hex_90.Thm_GlobalTheory_SplitUniq_eq_of_le_one_iff
-- name    : GlobalTheory.SplitUniq.eq_of_le_one_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:16:21.187612+00:00
-- url     : https://prove2.me/theorems/2d906aee-da37-56fd-a96e-c8723762f1f1
-- title:
--   Split Uniq: eq of le one iff
-- statement:
--   The Split Uniq construction uses the eq of le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitPlaceEqOfPlaceEq.lean#L96-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CmFieldSplitPlaceEqOfPlaceEq.lean#L96-L130

import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsReductionActionChosenPlaces
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_3b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmFieldSplitPlaceEqOfPlaceEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory GlobalTheory.SplitUniq
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "Lp" => maximalRealSubfield L

theorem GlobalTheory.SplitUniq.eq_of_le_one_iff (v : HeightOneSpectrum (𝓞 Lp)) (i i' : L →ₐ[Lp] v.adicCompletion Lp)
    (h : ∀ x : L, Valued.v (i x) ≤ 1 ↔ Valued.v (i' x) ≤ 1) : i = i' := by sorry
