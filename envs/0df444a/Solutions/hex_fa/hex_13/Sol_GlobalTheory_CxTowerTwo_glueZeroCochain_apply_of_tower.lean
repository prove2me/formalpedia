-- Prove2me | solution 1 for GlobalTheory.CxTowerTwo.glueZeroCochain_apply_of_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:23:25.32092+00:00
-- url     : https://prove2.me/submissions/51508e69-59ea-4e8d-ba1b-856c2aeaa6e5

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
variable (hQ : ∀ m n T, m ≤ n → Q m T → Q n T) (hex : ∀ T, ∃ n, Q n T) (M : Coef C)
include hQ
namespace GlobalTheory.CxTowerTwo
theorem _root_.solution (g : ∀ n, (M.res (Q n).ι).c0)
    (hc : ∀ n (T : C) (h : Q n T) (k : Q (n + 1) T), g (n + 1) ⟨T, k⟩ = g n ⟨T, h⟩)
    (m : ℕ) (T : C) (h : Q m T) : glue0 hex M g T = g m ⟨T, h⟩ := by
  have mono : ∀ n m, n ≤ m → ∀ (T : C) (h : Q n T) (k : Q m T), g m ⟨T, k⟩ = g n ⟨T, h⟩ := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intros; rfl
    | succ m hnm ih =>
      intro T h k
      rw [hc m T (hQ _ _ _ hnm h) k]
      exact ih T h _
  have hn := (hex T).choose_spec
  exact (mono _ (max (hex T).choose m) (le_max_left _ _) T hn (hQ _ _ _ (le_max_right _ _) h)).symm.trans
    (mono m _ (le_max_right _ _) T h _)
end GlobalTheory.CxTowerTwo
