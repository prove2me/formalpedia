-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.ex4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:20:52.545392+00:00
-- url     : https://prove2.me/submissions/2303d9d8-e047-4ba1-b2ce-950d22b90da2

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion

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
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C : Type u} [Category.{0} C] {Q : ℕ → ObjectProperty C}
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (T T' T'' T''' : C) :
    ∃ n, Q n T ∧ Q n T' ∧ Q n T'' ∧ Q n T''' := by
  obtain ⟨a, ha, ha', ha''⟩ := ex3 hQ hex T T' T''
  obtain ⟨b, hb⟩ := hex T'''
  exact ⟨max a b, hQ _ _ _ (le_max_left _ _) ha, hQ _ _ _ (le_max_left _ _) ha',
    hQ _ _ _ (le_max_left _ _) ha'', hQ _ _ _ (le_max_right _ _) hb⟩
end GlobalTheory.CxTowerTwo
