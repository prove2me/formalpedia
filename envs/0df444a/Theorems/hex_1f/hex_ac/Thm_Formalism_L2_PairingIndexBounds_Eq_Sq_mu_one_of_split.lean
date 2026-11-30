-- Prove2me | Theorems.hex_1f.hex_ac.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_mu_one_of_split
-- name    : Formalism.L2.PairingIndexBounds.Eq.Sq.mu_one_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:29:19.943559+00:00
-- url     : https://prove2.me/theorems/1facaf7a-33e5-5c3b-99d3-f561a3146154
-- title:
--   Sq: mu one of split
-- statement:
--   The Sq construction uses the mu one of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L146-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/SplitTripleEquations/MuOneOfSplit.lean#L146-L267

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit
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

theorem Formalism.L2.PairingIndexBounds.Eq.Sq.mu_one_of_split {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ A A' : AddSubgroup V}
    (hT : TripleData H α Λ₁ Λ₂ Λ₃) (hS : SplitTri H α Λ₁ Λ₂ Λ₃ A A')
    (hF : ∃ F ∈ fixedBy H α Λ₁, F ≠ 0) :
    ∃ S₂ S₃ : Finset V, IsReps Λ₁ Λ₂ S₂ ∧ IsReps Λ₂ Λ₃ S₃ ∧ tripleMu H α Λ₁ Λ₂ Λ₃ S₂ S₃ = 1 := by sorry
