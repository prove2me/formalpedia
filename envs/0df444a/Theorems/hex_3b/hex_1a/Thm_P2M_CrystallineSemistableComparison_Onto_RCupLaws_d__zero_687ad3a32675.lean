-- Prove2me | Theorems.hex_3b.hex_1a.Thm_P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_687ad3a32675
-- name    : P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_687ad3a32675
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:26:20.047487+00:00
-- url     : https://prove2.me/theorems/3b1a18fc-4341-5fb9-a0e8-905e3ccea8b8
-- title:
--   P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero 687ad3a32675: P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero 687ad3a32675
-- statement:
--   The P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero 687ad3a32675 construction uses the P2 M Crystalline Semistable Comparison Onto RCup Laws d  zero 687ad3a32675 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L70-L71

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_4b.hex_bc.Thm_P2M_GlobalTheory_EtC_AWChain_d__zero_b67c8a2ef893
import Theorems.hex_f4.hex_48.Thm_P2M_GlobalTheory_EtC_PrCx_d__zero_2d1ac5459469
import Theorems.hex_a2.hex_db.Thm_P2M_GlobalTheory_PrAcyc_d__zero_4cfb466c56ef
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
variable (P : CH.Pairing F₁ F₂ F₃) {p q : ℕ} (f : CH.Cn F₁ p) (g : CH.Cn F₂ q)

theorem P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_687ad3a32675 {N a : ℕ} (α : SimplexCategory.mk a ⟶ SimplexCategory.mk N) (β : SimplexCategory.mk 0 ⟶ SimplexCategory.mk N) :
    Pr.d₂ (⟨a, 0, α, β⟩ : Pr N) = 0 := by sorry

alias «CrystallineSemistableComparison».«Onto».«RCupLaws».«d₂_zero» := P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__zero_687ad3a32675
