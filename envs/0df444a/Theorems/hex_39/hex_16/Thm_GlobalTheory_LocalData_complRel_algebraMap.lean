-- Prove2me | Theorems.hex_39.hex_16.Thm_GlobalTheory_LocalData_complRel_algebraMap
-- name    : GlobalTheory.LocalData.complRel_algebraMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:55:43.809153+00:00
-- url     : https://prove2.me/theorems/3916d928-81c1-5832-bd2e-9370dbc156b3
-- title:
--   Local Data: compl Rel algebra Map
-- statement:
--   The Local Data construction uses the compl Rel algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L212-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsContinuousPadic.lean#L212-L217

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S.Loc NumberField IsDedekindDomain ValuativeRel Topology Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocalData
variable {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.LocalData.complRel_algebraMap (x y : F) : letI := complRel p
    (algebraMap F (p.adicCompletion F) x ≤ᵥ algebraMap F (p.adicCompletion F) y) ↔
      p.valuation F x ≤ p.valuation F y := by sorry
