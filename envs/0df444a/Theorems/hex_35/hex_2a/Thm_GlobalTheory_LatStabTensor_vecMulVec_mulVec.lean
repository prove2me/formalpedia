-- Prove2me | Theorems.hex_35.hex_2a.Thm_GlobalTheory_LatStabTensor_vecMulVec_mulVec
-- name    : GlobalTheory.LatStabTensor.vecMulVec_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:44:40.378178+00:00
-- url     : https://prove2.me/theorems/352ade28-5001-5ef9-b296-e75442c3f185
-- title:
--   Lat Stab Tensor: vec Mul Vec mul Vec
-- statement:
--   The Lat Stab Tensor construction uses the vec Mul Vec mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStabilizerInertSphere.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStabilizerInertSphere.lean#L14-L19

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_96.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerPreservesVacuumConditionAtPlace
import Definitions.hex_d9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemAdelicLatticeAtPlaceOfTensorWithLattice
import Definitions.hex_c6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStabilizerInertSphere
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.LatStabTensor

theorem GlobalTheory.LatStabTensor.vecMulVec_mulVec {R : Type} [CommRing R] {n d : ℕ} (u : Fin n → R) (A : Matrix (Fin d) (Fin d) R)
    (z : Fin d → R) : Matrix.vecMulVec u (A *ᵥ z) = Matrix.vecMulVec u z * Aᵀ := by sorry
