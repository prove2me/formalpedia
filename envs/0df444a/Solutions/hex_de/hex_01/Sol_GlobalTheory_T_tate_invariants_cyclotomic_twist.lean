-- Prove2me | solution 1 for GlobalTheory.T.tate_invariants_cyclotomic_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:57:37.103822+00:00
-- url     : https://prove2.me/submissions/07e18306-acfd-4d29-99f2-8cfb66e4143d

import Mathlib
import Definitions.hex_4c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwist
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Theorems.hex_fb.hex_a1.Thm_GlobalTheory_CyclotomicTowerSubgroupInclusions_invariants_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (act : GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : GQ l →* ℚ_[l]ˣ), IsActC act → IsCyc χ → ∀ (K : FinExt l), ∀ j : ℕ, Lev l j → ∀ (i : ℤ) (y : PadicComplex l), (∀ g ∈ Gj K j, chiC χ i g * act g y = y) → (i ≠ 0 → y = 0) ∧ (i = 0 → y ∈ inC (Ks K j)) := by
  first | exact @GlobalTheory.CyclotomicTowerSubgroupInclusions.invariants_twist | exact GlobalTheory.CyclotomicTowerSubgroupInclusions.invariants_twist | (intros; apply GlobalTheory.CyclotomicTowerSubgroupInclusions.invariants_twist <;> assumption)
end _root_.GlobalTheory.T
