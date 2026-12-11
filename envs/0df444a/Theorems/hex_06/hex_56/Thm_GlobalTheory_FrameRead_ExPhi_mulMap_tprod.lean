-- Prove2me | Theorems.hex_06.hex_56.Thm_GlobalTheory_FrameRead_ExPhi_mulMap_tprod
-- name    : GlobalTheory.FrameRead.ExPhi.mulMap_tprod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:46:32.245363+00:00
-- url     : https://prove2.me/theorems/065675f5-4c4f-5cde-90f0-3e561ad55981
-- title:
--   Ex Phi: mul Map tprod
-- statement:
--   The Ex Phi construction uses the mul Map tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualWeylTensorLiftCoefficientSpace.lean#L100-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualWeylTensorLiftCoefficientSpace.lean#L100-L103

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VariableMatrixDetPolyPowMulMemDualWeylStatement
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_6a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualWeylTensorLiftCoefficientSpace
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameRead GlobalTheory.FrameRead.ExPhi

theorem GlobalTheory.FrameRead.ExPhi.mulMap_tprod (C : Type) [Field C] {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) (lamW : ι → ℕ → ℕ)
    (y : ∀ τ, dualWeyl C n n (res n (lamW τ))) :
    mulMap C n lamW (PiTensorProduct.tprod C y) = ten fun τ => (y τ : MvPolynomial (Fin n × Fin n) C) := by sorry
