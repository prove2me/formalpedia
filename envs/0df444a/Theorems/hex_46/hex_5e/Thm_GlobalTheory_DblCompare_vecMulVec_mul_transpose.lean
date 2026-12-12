-- Prove2me | Theorems.hex_46.hex_5e.Thm_GlobalTheory_DblCompare_vecMulVec_mul_transpose
-- name    : GlobalTheory.DblCompare.vecMulVec_mul_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:01.896179+00:00
-- url     : https://prove2.me/theorems/465e554b-da73-5704-9c14-0f1f7434d236
-- title:
--   Dbl Compare: vec Mul Vec mul transpose
-- statement:
--   The Dbl Compare construction uses the vec Mul Vec mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairFourth.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairFourth.lean#L97-L102

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryCharacterTrivialOfSiegelStatement
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Definitions.hex_c9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceLeftStatement
import Definitions.hex_9f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousExtensionDoubledUnitaryStatement
import Definitions.hex_2d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRightStatement
import Definitions.hex_56.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairFourth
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblCompare

theorem GlobalTheory.DblCompare.vecMulVec_mul_transpose {m k : Type} [Fintype k] {R : Type} [CommRing R] (y : m → R) (w : k → R)
    (G : Matrix k k R) : Matrix.vecMulVec y w * Gᵀ = Matrix.vecMulVec y (G *ᵥ w) := by sorry
