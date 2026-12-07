-- Prove2me | Theorems.hex_13.hex_f2.Thm_GlobalTheory_DblEvalLaw_val_swapU
-- name    : GlobalTheory.DblEvalLaw.val_swapU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:29:28.088574+00:00
-- url     : https://prove2.me/theorems/13f2e6b2-ee05-539e-8b85-0c0b4225d85f
-- title:
--   Dbl Eval Law: val swap U
-- statement:
--   The Dbl Eval Law construction uses the val swap U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L102-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L102-L102

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.DblEvalLaw
open Matrix
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
  {β m' : Type} [Fintype β] [DecidableEq β] [Fintype m'] [DecidableEq m'] (e : m' ⊕ m' ≃ β)

theorem GlobalTheory.DblEvalLaw.val_swapU (J : Matrix m' m' A) : ((swapU c e J : GL (β ⊕ β) A) : Matrix (β ⊕ β) (β ⊕ β) A) = swapMat e := by sorry
