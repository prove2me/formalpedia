-- Prove2me | Theorems.hex_21.hex_70.Thm_GlobalTheory_T_rankOne_fg_lattice_eq_fractionalIdeal_smul_vector
-- name    : GlobalTheory.T.rankOne_fg_lattice_eq_fractionalIdeal_smul_vector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:52:19.01214+00:00
-- url     : https://prove2.me/theorems/217092db-5590-5c56-9a20-29339265db7e
-- title:
--   T: rank One fg lattice eq fractional Ideal smul vector
-- statement:
--   The T construction uses the rank One fg lattice eq fractional Ideal smul vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneFgLatticeEqFractionalIdealSmulVectorStatement.lean#L8-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneFgLatticeEqFractionalIdealSmulVectorStatement.lean#L8-L12

import Mathlib
import Definitions.hex_f0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneFgLatticeEqFractionalIdealSmulVector
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_a3.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Dets
import Definitions.hex_9a.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneFgLatticeEqFractionalIdealSmulVectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rankOne_fg_lattice_eq_fractionalIdeal_smul_vector : ∀ {K : Type} [Field K] [NumberField K] {m : ℕ} (ell : Submodule (𝓞 K) (Fin m → K)),
    ReciprocityTheory.GeometryOfNumbersTheory.latRank K ell = 1 → ell.FG →
    ∃ v : Fin m → K, v ≠ 0 ∧ ∃ 𝔟 : Submodule (𝓞 K) K, 𝔟.FG ∧ 𝔟 ≠ ⊥ ∧
      ∀ e, e ∈ ell ↔ ∃ β ∈ 𝔟, e = β • v := by sorry
