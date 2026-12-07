-- Prove2me | Theorems.hex_44.hex_41.Thm_GlobalTheory_LeviModulusAdapted_mul_mem_imA
-- name    : GlobalTheory.LeviModulusAdapted.mul_mem_imA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:37:50.342554+00:00
-- url     : https://prove2.me/theorems/44411c0c-8349-5194-8b62-67fe089e1bcf
-- title:
--   Levi Modulus Adapted: mul mem im A
-- statement:
--   The Levi Modulus Adapted construction uses the mul mem im A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviUnipotentHaarFactor.lean#L288-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviUnipotentHaarFactor.lean#L288-L290

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_9d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedNonzero
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_c6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProductGroups
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHomeomorphHeisenberg
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingLinearEquivUnit
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarCharMulConjEqAbs
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMapPreservesRationalPoints
import Definitions.hex_be.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulusAdapted
open GlobalTheory.LeviModulus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.LeviModulusAdapted.mul_mem_imA {a z : AE F E} (ha : cA σ a = a) (hz : z ∈ imA σ) : a * z ∈ imA σ := by sorry
