-- Prove2me | Theorems.hex_25.hex_52.Thm_GlobalTheory_DetIdeal_exists_detIdeal
-- name    : GlobalTheory.DetIdeal.exists_detIdeal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:53:49.997043+00:00
-- url     : https://prove2.me/theorems/25526551-7aad-47ba-bd92-49e1ba6f8334
-- title:
--   Det Ideal: exists det Ideal
-- statement:
--   The Det Ideal construction uses the exists det Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetIdealSelfDualLatticeAndInterStandard.lean#L279-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetIdealSelfDualLatticeAndInterStandard.lean#L279-L300

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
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
open GlobalTheory GlobalTheory.DetIdeal
open NumberField Formalism.L2.Pj GlobalTheory.BetaEx
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
variable [IsCMField E]

theorem GlobalTheory.DetIdeal.exists_detIdeal (Λ : GenLat E n) (hΛ : Λ.Unimod) :
    ∃ J : Ideal (𝓞 E), J ≠ ⊥ ∧
      Ideal.absNorm J = (Λ.Ln.toAddSubgroup.addSubgroupOf Λ.La.toAddSubgroup).index ∧
      detSpan Λ.Ln = J • detSpan Λ.La ∧
      detSpan Λ.Ln = Submodule.map (Algebra.linearMap (𝓞 E) E) (GlobalTheory.SW.conjI J) := by sorry
