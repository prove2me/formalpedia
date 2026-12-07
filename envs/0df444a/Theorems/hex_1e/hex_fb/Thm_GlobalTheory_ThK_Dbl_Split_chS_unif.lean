-- Prove2me | Theorems.hex_1e.hex_fb.Thm_GlobalTheory_ThK_Dbl_Split_chS_unif
-- name    : GlobalTheory.ThK.Dbl.Split.chS_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:39:20.937283+00:00
-- url     : https://prove2.me/theorems/1efb52ac-447c-5a8b-a121-f196ee02c7bf
-- title:
--   Split: ch S unif
-- statement:
--   The Split construction uses the ch S unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrSplit.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocUnrSplit.lean#L66-L68

import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
import Definitions.hex_56.hex_86.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitA
import Definitions.hex_d7.hex_bb.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplitL
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_f5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormUniformiserEqInvAbsNorm
import Definitions.hex_dc.hex_32.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Split
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.Doubling (absE)
open GlobalTheory.SplitFlip (invT)
open Matrix (fromBlocks fromRows GeneralLinearGroup)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {Y : Spc F E n}

theorem GlobalTheory.ThK.Dbl.Split.chS_unif {χ : Chr F E} {τ : E →ₐ[F] Fv F v} (h : UnrAt χ (splitPrime τ)) (s : ℂ) :
    chS χ τ s (unifAt v) = val χ (splitPrime τ) * npow v (-s) := by sorry
