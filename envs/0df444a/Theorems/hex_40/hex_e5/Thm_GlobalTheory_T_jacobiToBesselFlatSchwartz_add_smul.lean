-- Prove2me | Theorems.hex_40.hex_e5.Thm_GlobalTheory_T_jacobiToBesselFlatSchwartz_add_smul
-- name    : GlobalTheory.T.jacobiToBesselFlatSchwartz_add_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:24:41.602991+00:00
-- url     : https://prove2.me/theorems/40e5c96b-8f4b-5a65-b3ad-abda4f549bec
-- title:
--   T: jacobi To Bessel Flat Schwartz add smul
-- statement:
--   The T construction uses the jacobi To Bessel Flat Schwartz add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JacobiToBesselFlatSchwartzAddSmulStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/JacobiToBesselFlatSchwartzAddSmulStatement.lean#L8-L9

import Mathlib
import Definitions.hex_80.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatSchwartzAddSmul
import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatSchwartzAddSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.StepData
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacobiToBesselFlatSchwartz_add_smul : ∀ (D : D7), FlatLaw D → ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (σ : ℕ) (J : JacLev D (σ + 1)) (B : BesLev D σ) (st : StepFB ψ J B) (f g : WO J.W B.V → ℂ), IsThetaFunO ψ J.W B.V f → IsThetaFunO ψ J.W B.V g → flatFB st (f + g) = flatFB st f + flatFB st g ∧ ∀ a : ℂ, flatFB st (a • f) = a • flatFB st f := by sorry
