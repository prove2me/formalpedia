-- Prove2me | Theorems.hex_03.hex_bb.Thm_GlobalTheory_BottomRebase_frame_change
-- name    : GlobalTheory.BottomRebase.frame_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:16:33.169134+00:00
-- url     : https://prove2.me/theorems/03bbf146-a622-5770-9ea7-bb7da500c263
-- title:
--   Bottom Rebase: frame change
-- statement:
--   The Bottom Rebase construction uses the frame change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleRootOfUnityTwist.lean#L33-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomTriangleRootOfUnityTwist.lean#L33-L201

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomFramesChangeStageZero
import Definitions.hex_a0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairSecondIsSchwartzBruhatConjHalf
import Definitions.hex_92.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairFirstFrameChangeUnitTranslate
import Definitions.hex_b5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardThetaPairSecondFrameChangeUnitTranslate
import Definitions.hex_0b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryStabilizerTransitionSelfDualFrames
import Definitions.hex_81.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleRootOfUnityTwist
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_d1.hex_6b.Thm_P2M_GlobalTheory_FourthRootStd_h__b075c7be4d2f
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.BottomFrames
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BottomRebase
set_option maxHeartbeats 4000000

theorem GlobalTheory.BottomRebase.frame_change {D : D7} {T : Type} {A A' WW : HSp D} (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (hθ : IsInfFam θ)
    (α β : T → ((AE D)ˣ →* Circle)) (νH : T → Formalism.L2.Host.HChar D.host.E) (S : T → Finset (Formalism.L2.DIV.Pl D.host.E))
    (Y : Tri T A A' WW) (hI : Y.Is ψ θ α β νH S) (b : GL (Fin WW.rank) (EAf D)) (fW : Formalism.L2.DIV.IsFrame b Y.rW.Λ) :
    ∃ (Z : Tri T A A' WW) (v : T → ℂ), Z.Is ψ θ α β νH S ∧ Z.rA = Y.rA ∧ Z.rA' = Y.rA' ∧ Z.rW = ⟨Y.rW.Λ, b, Y.rW.s, Y.rW.B⟩ ∧
      (∀ t, ∃ n : ℕ, 0 < n ∧ v t ^ n = 1) ∧ ∀ c : T → ℂ, Y.IsConst ψ θ c → Z.IsConst ψ θ (fun t => v t * c t) := by sorry
