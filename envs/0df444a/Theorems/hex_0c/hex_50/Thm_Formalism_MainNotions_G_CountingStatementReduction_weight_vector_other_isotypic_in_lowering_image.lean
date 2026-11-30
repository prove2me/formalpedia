-- Prove2me | Theorems.hex_0c.hex_50.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_vector_other_isotypic_in_lowering_image
-- name    : Formalism.MainNotions.G.CountingStatementReduction.weight_vector_other_isotypic_in_lowering_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:43:43.585376+00:00
-- url     : https://prove2.me/theorems/0c50b925-b4b6-457c-b58e-974b693aad32
-- title:
--   Counting Statement Reduction: weight vector other isotypic in lowering image
-- statement:
--   The Counting Statement Reduction construction uses the weight vector other isotypic in lowering image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1891-L1910
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1891-L1910

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.weight_vector_other_isotypic_in_lowering_image {E : GLOps n K V} (hE : IsGLRep E) {mu ν : Fin n → ℤ} (hne : mu ≠ ν) {x : V}
    (hx : x ∈ isoSub E ν) (hw : x ∈ weightSp E mu) : x ∈ lowIm E := by sorry
