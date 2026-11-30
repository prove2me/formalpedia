-- Prove2me | Theorems.hex_2c.hex_82.Thm_GlobalTheory_DetIdeal_exists_index_ideal_pair
-- name    : GlobalTheory.DetIdeal.exists_index_ideal_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:42:18.896107+00:00
-- url     : https://prove2.me/theorems/2c82fe1c-d1aa-5b1d-bd8c-6b4b3d9d05c3
-- title:
--   Det Ideal: exists index ideal pair
-- statement:
--   The Det Ideal construction uses the exists index ideal pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetIdealSelfDualLatticeAndInterStandard.lean#L18-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetIdealSelfDualLatticeAndInterStandard.lean#L18-L68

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

theorem GlobalTheory.DetIdeal.exists_index_ideal_pair (A B : Submodule (𝓞 E) (Fin n → E)) (hA : A.FG) (hb : Bdd (B ⊔ A))
    (ht : ∀ m ∈ A, ∃ a : 𝓞 E, a ≠ 0 ∧ a • m ∈ B) :
    ∃ 𝔞 : Ideal (𝓞 E), 𝔞 ≠ ⊥ ∧ detSpan (A ⊓ B) = 𝔞 • detSpan A ∧ detSpan B = 𝔞 • detSpan (B ⊔ A) ∧
      Ideal.absNorm 𝔞 = (A ⊓ B).toAddSubgroup.relIndex A.toAddSubgroup := by sorry
