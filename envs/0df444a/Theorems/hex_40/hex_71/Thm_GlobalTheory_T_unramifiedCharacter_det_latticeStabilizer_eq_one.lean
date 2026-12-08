-- Prove2me | Theorems.hex_40.hex_71.Thm_GlobalTheory_T_unramifiedCharacter_det_latticeStabilizer_eq_one
-- name    : GlobalTheory.T.unramifiedCharacter_det_latticeStabilizer_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:21:49.717722+00:00
-- url     : https://prove2.me/theorems/407136a1-28e4-5be1-ba57-18538cb2574d
-- title:
--   T: unramified Character det lattice Stabilizer eq one
-- statement:
--   The T construction uses the unramified Character det lattice Stabilizer eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedCharacterDetLatticeStabilizerEqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOne
import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedCharacterDetLatticeStabilizerEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramifiedCharacter_det_latticeStabilizer_eq_one : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : Type) [Fintype n] [DecidableEq n] (L : Submodule 𝒪[k] (n → k)), L.IsLattice k → ∀ g ∈ latStab L, ∀ μ : kˣ →* ℂˣ, IsUnram μ → μ (Matrix.GeneralLinearGroup.det g) = 1 := by sorry
