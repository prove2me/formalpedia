-- Prove2me | Theorems.hex_26.hex_70.Thm_GlobalTheory_ResidueEisenstein_ModConj_SkewSplit_split_apply
-- name    : GlobalTheory.ResidueEisenstein.ModConj.SkewSplit.split_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:33:48.031315+00:00
-- url     : https://prove2.me/theorems/26705bf4-0224-514f-9055-f378e7fbfbb3
-- title:
--   Skew Split: split apply
-- statement:
--   The Skew Split construction uses the split apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddHaarCharSkewHermitianNormScale.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AddHaarCharSkewHermitianNormScale.lean#L134-L137

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_43.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrOfIsotropic
import Definitions.hex_1f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinatesGroupLaw
import Definitions.hex_40.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFrameCoordsOfMemIsotropicUnipoten
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoords
import Definitions.hex_10.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrame
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupProperties
import Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalProperties
import Definitions.hex_61.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectHaarMeasureProduct
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_40.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSkewA
import Definitions.hex_bf.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarCharMulConjEqAbs
import Definitions.hex_b2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongr
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddHaarCharSkewHermitianNormScale
import Theorems.hex_7f.hex_89.Thm_Formalism_L2_Col_GSD_Slice_split_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_30.hex_4c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeIntertwinersInert_HeckeRows_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
open GlobalTheory.ResidueEisenstein.ModConj
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus
noncomputable section
open GlobalTheory GlobalTheory.ResidueEisenstein GlobalTheory.ResidueEisenstein.ModConj GlobalTheory.ResidueEisenstein.ModConj.SkewSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ResidueEisenstein.ModConj.SkewSplit.split_apply (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (j : ℕ) (δ : E) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ)
    (p : skewA σ j × skewA σ j) :
    split σ hσ j δ hδ0 hδ p = (p.1 : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)) +
      inclR (F := F) (AF F) δ • (p.2 : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)) := by sorry
