-- Prove2me | Theorems.hex_1e.hex_b9.Thm_GlobalTheory_CCRFock_atPl_linear_dep
-- name    : GlobalTheory.CCRFock.atPl_linear_dep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:42.298629+00:00
-- url     : https://prove2.me/theorems/1eb90f0e-c76f-5299-8f8f-5f6610af2c61
-- title:
--   CCRFock: at Pl linear dep
-- statement:
--   The CCRFock construction uses the at Pl linear dep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMapOfCanonicalCommutationPlacewiseSignature.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockMapOfCanonicalCommutationPlacewiseSignature.lean#L19-L30

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_02.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockMapOfCanonicalCommutationRelations
import Definitions.hex_ac.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingOperatorsPolynomialEvalPderiv
import Definitions.hex_08.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfMapPderivEqAndMapOneNeZero
import Definitions.hex_e0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorOfCoordsEqSumMulLeftPderiv
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PderivProdRenameSigmaOfNotMem
import Definitions.hex_6b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineSignMulSelf
import Definitions.hex_2a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMapOfCanonicalCommutationPlacewiseSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD
noncomputable section
open GlobalTheory GlobalTheory.CCRFock
open MvPolynomial

theorem GlobalTheory.CCRFock.atPl_linear_dep {W : Type} [Fintype W] [DecidableEq W] {Λ : W → Type} (w : W) :
    ∃ L : Module.End ℂ (MvPolynomial (Λ w) ℂ) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] v : W, MvPolynomial (Λ v) ℂ),
      ∀ A, L A = GlobalTheory.RealLift.atPl (V := fun v : W => MvPolynomial (Λ v) ℂ) w A := by sorry
