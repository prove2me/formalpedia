-- Prove2me | Theorems.hex_0f.hex_78.Thm_P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_9635d13ff422
-- name    : P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_9635d13ff422
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:25:47.323889+00:00
-- url     : https://prove2.me/theorems/0f7880e7-709f-5498-94fb-0ef1b3740145
-- title:
--   P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 9635d13ff422: P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 9635d13ff422
-- statement:
--   The P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 9635d13ff422 construction uses the P2 M Crystalline Semistable Comparison Onto RCup Laws d  succ 9635d13ff422 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean#L65-L68

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
import Theorems.hex_0f.hex_8f.Thm_P2M_GlobalTheory_EtC_AWChain_d__succ_0ce681c6cf4d
import Theorems.hex_48.hex_ee.Thm_P2M_GlobalTheory_EtC_PrCx_d__succ_6a8555a713b5
import Theorems.hex_46.hex_cb.Thm_P2M_GlobalTheory_PrAcyc_d__succ_7a81d8c385e8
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

theorem P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_9635d13ff422 {N a r : ℕ} (α : SimplexCategory.mk (a + 1) ⟶ SimplexCategory.mk N)
    (β : SimplexCategory.mk r ⟶ SimplexCategory.mk N) :
    Pr.d₁ (⟨a + 1, r, α, β⟩ : Pr N) =
      ∑ i : Fin (a + 2), Finsupp.single (⟨a, r, SimplexCategory.δ i ≫ α, β⟩ : Pr N) ((-1) ^ (i : ℕ)) := by sorry

alias «CrystallineSemistableComparison».«Onto».«RCupLaws».«d₁_succ» := P2M_CrystallineSemistableComparison_Onto_RCupLaws_d__succ_9635d13ff422
