-- Prove2me | Theorems.hex_3c.hex_59.Thm_GlobalTheory_StabUnfold_RatPts_inclE_injective
-- name    : GlobalTheory.StabUnfold.RatPts.inclE_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:11.289219+00:00
-- url     : https://prove2.me/theorems/3c598ff5-b1f8-50b2-ac93-5f29912d6b3d
-- title:
--   Rat Pts: incl E injective
-- statement:
--   The Rat Pts construction uses the incl E injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ImageRationalOrthComplementUnitaryEqRationalStab.lean#L136-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ImageRationalOrthComplementUnitaryEqRationalStab.lean#L136-L146

import Mathlib
import Definitions.hex_d5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFinEmb
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualOfAnisotropicOrthogonal
import Definitions.hex_b8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryOrthogonalEmbeddingStabilizerStatement
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_3f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnipotentRadicalMemAdelic
import Definitions.hex_d3.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImageRationalOrthComplementUnitaryEqRationalStab
import Theorems.hex_20.hex_dc.Thm_Formalism_UG_P_inclE_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.StabUnfold
open scoped TensorProduct
open GlobalTheory GlobalTheory.StabUnfold GlobalTheory.StabUnfold.RatPts
open GlobalTheory.RatDiscrete

theorem GlobalTheory.StabUnfold.RatPts.inclE_injective (I : AutInst) :
    Function.Injective (Formalism.UG.inclE (F := I.F) (E := I.E) (Af I.F)) := by sorry
