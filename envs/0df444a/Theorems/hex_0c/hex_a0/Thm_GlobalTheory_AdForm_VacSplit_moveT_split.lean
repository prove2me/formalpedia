-- Prove2me | Theorems.hex_0c.hex_a0.Thm_GlobalTheory_AdForm_VacSplit_moveT_split
-- name    : GlobalTheory.AdForm.VacSplit.moveT_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:32:55.690778+00:00
-- url     : https://prove2.me/theorems/0ca0d89b-a805-53aa-84ef-e71d45281a87
-- title:
--   Vac Split: move T split
-- statement:
--   The Vac Split construction uses the move T split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MovedVacuumInvariantUnderSingleSplitPlace.lean#L72-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MovedVacuumInvariantUnderSingleSplitPlace.lean#L72-L216

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_01.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacTIff
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnStepsAreStandardHermitianPairs
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedWeilVacuumEqVacuumOfMovedLatticesStatement
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_2e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedThetaFamilyVectorsLatticesThetaZero
import Definitions.hex_43.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FamilyLaws
import Definitions.hex_3f.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LeviFactorCharactersSplitPlace
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicTranslateStandardLatticeIsSelfDualStatement
import Definitions.hex_9a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionMovesByTranslatePairStatement
import Definitions.hex_6e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFinitePartMemHomLatticeCompletionIffStatement
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDetRootCharMulStatement
import Definitions.hex_75.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlacePairMovesLatticeVacuumReadingStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedVacuumInvariantUnderSingleSplitPlace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.VacSplit
open GlobalTheory.ThetaMove Formalism.L2.Th1.H
set_option maxHeartbeats 1600000

theorem GlobalTheory.AdForm.VacSplit.moveT_split : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) ψ θ, IsStdChar (I.rec7 l Z) ψ (-1) → IsInfFam θ → ∀ (i : ℕ) (hi : i + 1 ≤ B.R.m) vac, IsVacO ψ θ ((I.rec7 l Z).sp.X i) ((I.rec7 l Z).sp.X (i + 1)) (fun _ => 1) (fun _ => 1) (intVec _ _) (intVec _ _) vac → ∀ (a : I.ι) μ om, ChrEq μ (I.C.mu0 ⟨i, hi⟩ * I.xi a) → IsWeilDatumO ψ _ _ μ μ om → ∀ c₀ g h, g ∈ GfC _ → h ∈ GfC _ → GlobalTheory.AdForm.VacAll.MoveT I l Z θ i hi c₀ μ om vac (g) (h) → ∀ e, IsSplitIdem (I.rec7 l Z) e → ∀ s s', SuppAt e _ s → SuppAt e _ s' → GlobalTheory.AdForm.VacAll.MoveT I l Z θ i hi c₀ μ om vac (s * g) (s' * h) := by sorry
