-- Prove2me | Theorems.hex_0e.hex_bc.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_char_sum
-- name    : Formalism.L2.PairingIndexBounds.Eq.Sq.char_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:28:55.738273+00:00
-- url     : https://prove2.me/theorems/0ebc3e23-5194-5bdf-be82-a8c430ec7be2
-- title:
--   Sq: char sum
-- statement:
--   The Sq construction uses the char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L75-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L75-L112

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
import Theorems.hex_05.hex_99.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_char_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.PairingIndexBounds.Eq.Sq.char_sum {G K : AddSubgroup V} {R : Finset V} (hRG : ∀ x ∈ R, x ∈ G)
    (hu : ∀ x ∈ R, ∀ y ∈ R, x - y ∈ K → x = y) (hc : ∀ y ∈ G, ∃ x ∈ R, y - x ∈ K)
    (χ : V → ℂ) (hmul : ∀ x y, χ (x + y) = χ x * χ y) (hK : ∀ k ∈ K, χ k = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ x ∈ R, χ x = r := by sorry
