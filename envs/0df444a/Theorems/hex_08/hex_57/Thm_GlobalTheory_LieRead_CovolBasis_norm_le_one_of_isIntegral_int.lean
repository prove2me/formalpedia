-- Prove2me | Theorems.hex_08.hex_57.Thm_GlobalTheory_LieRead_CovolBasis_norm_le_one_of_isIntegral_int
-- name    : GlobalTheory.LieRead.CovolBasis.norm_le_one_of_isIntegral_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:29:45.225841+00:00
-- url     : https://prove2.me/theorems/0857ca5b-96ce-5e10-a7e7-748d44291e47
-- title:
--   Covol Basis: norm le one of is Integral int
-- statement:
--   The Covol Basis construction uses the norm le one of is Integral int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePadicGradingDet.lean#L13-L18

import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Definitions.hex_5b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingDet
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead Matrix
open GlobalTheory GlobalTheory.LieRead GlobalTheory.LieRead.CovolBasis

theorem GlobalTheory.LieRead.CovolBasis.norm_le_one_of_isIntegral_int {k : Type} [NormedField k] [IsUltrametricDist k] {y : k}
    (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by sorry
