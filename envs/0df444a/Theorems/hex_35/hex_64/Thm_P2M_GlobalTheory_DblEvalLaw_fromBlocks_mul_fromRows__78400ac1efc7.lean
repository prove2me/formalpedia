-- Prove2me | Theorems.hex_35.hex_64.Thm_P2M_GlobalTheory_DblEvalLaw_fromBlocks_mul_fromRows__78400ac1efc7
-- name    : P2M_GlobalTheory_DblEvalLaw_fromBlocks_mul_fromRows__78400ac1efc7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:39.567505+00:00
-- url     : https://prove2.me/theorems/3564d4cd-06ec-5611-aa65-dd2bd63fdd09
-- title:
--   P2 M Global Theory Dbl Eval Law from Blocks mul from Rows  78400ac1efc7: P2 M Global Theory Dbl Eval Law from Blocks mul from Rows  78400ac1efc7
-- statement:
--   The P2 M Global Theory Dbl Eval Law from Blocks mul from Rows  78400ac1efc7 construction uses the P2 M Global Theory Dbl Eval Law from Blocks mul from Rows  78400ac1efc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L119-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxSymplecticDoubledHermitian.lean#L119-L122

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_36.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbs
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxSymplecticDoubledHermitian
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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

theorem P2M_GlobalTheory_DblEvalLaw_fromBlocks_mul_fromRows__78400ac1efc7 (P : Matrix β β A) (X Y : Matrix β β A) :
    (fromBlocks P 0 0 1 : Matrix (β ⊕ β) (β ⊕ β) A) * (fromRows X Y : Matrix (β ⊕ β) β A) = fromRows (P * X) Y := by sorry

alias «GlobalTheory».«DblEvalLaw».«fromBlocks_mul_fromRows'» := P2M_GlobalTheory_DblEvalLaw_fromBlocks_mul_fromRows__78400ac1efc7
