-- Prove2me | Theorems.hex_29.hex_bb.Thm_GlobalTheory_SUVol_DensOne_matR_injective
-- name    : GlobalTheory.SUVol.DensOne.matR_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:31:35.815135+00:00
-- url     : https://prove2.me/theorems/29bb81f1-3cf3-53bf-950e-44a6af14063a
-- title:
--   Dens One: mat R injective
-- statement:
--   The Dens One construction uses the mat R injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentHaarRealSUOfMap.lean#L96-L97

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)

theorem GlobalTheory.SUVol.DensOne.matR_injective : Function.Injective (matR Ψ G) := by sorry
