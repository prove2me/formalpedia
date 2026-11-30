-- Prove2me | Theorems.hex_3f.hex_6a.Thm_UpperTheory_finrank_gradedPiece_and_complexConjugation_invariants
-- name    : UpperTheory.finrank_gradedPiece_and_complexConjugation_invariants
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:26:40.874752+00:00
-- url     : https://prove2.me/theorems/3f6ab4cc-3f6d-5652-9d6e-d6b340a24f75
-- title:
--   Upper Theory: finrank graded Piece and complex Conjugation invariants
-- statement:
--   The Upper Theory construction uses the finrank graded Piece and complex Conjugation invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/FinrankGradedPieceAndComplexConjugationInvariant.lean#L90-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/FinrankGradedPieceAndComplexConjugationInvariant.lean#L90-L204

import Definitions.hex_8e.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsHostFrame
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_de.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FinrankGradedPieceAndComplexConjugationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia Module

theorem UpperTheory.finrank_gradedPiece_and_complexConjugation_invariants :
    ∀ {k D : Type} [Field k] [Group D] (η : D →* ℤˣ) (Ψ : D →* kˣ) (c : D), (2 : k) ≠ 0 → η c = -1 → Ψ c = 1 → ∀ j : ℤ,
        Module.Finite k (Gb k j) ∧ finrank k (Gb k j) = (3 - |j|).toNat ∧
          finrank k (LinearMap.ker (gRep η Ψ j c - LinearMap.id)) = if |j| ≤ 1 then 1 else 0 := by sorry
