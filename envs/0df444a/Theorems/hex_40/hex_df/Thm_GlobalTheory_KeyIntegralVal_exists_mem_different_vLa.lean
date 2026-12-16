-- Prove2me | Theorems.hex_40.hex_df.Thm_GlobalTheory_KeyIntegralVal_exists_mem_different_vLa
-- name    : GlobalTheory.KeyIntegralVal.exists_mem_different_vLa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:38:54.303587+00:00
-- url     : https://prove2.me/theorems/40df4011-c851-5522-a337-a7a2af6ebb5d
-- title:
--   Key Integral Val: exists mem different v La
-- statement:
--   The Key Integral Val construction uses the exists mem different v La property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeySectionValuationBoundsDifferent.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKeySectionValuationBoundsDifferent.lean#L27-L53

import Mathlib
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
import Definitions.hex_a6.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthDvdOfNeZero
import Definitions.hex_e6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeyScalarIsUnitOnIntegralModelsStatement
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniversalTripleFibreAtFramedPoint
import Definitions.hex_6a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisation
import Definitions.hex_cf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringComapEqNonunits
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_f5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModuliSchemePolarizedAbelianLevel
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyIntegralVal
open NumberField IsDedekindDomain Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects

theorem GlobalTheory.KeyIntegralVal.exists_mem_different_vLa {E F : Type} [Field E] [NumberField E] [Field F] [NumberField F] (σ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) : ∃ δ : 𝓞 E, δ ∈ differentIdeal ℤ (𝓞 E) ∧ δ ≠ 0 ∧
      vLa (R := 𝓞 F) w (σ (δ : E)) = (ord_vw w (conjDifferent σ) : ℤ) := by sorry
