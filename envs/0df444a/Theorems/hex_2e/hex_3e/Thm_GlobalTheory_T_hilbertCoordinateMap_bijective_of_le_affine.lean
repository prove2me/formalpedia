-- Prove2me | Theorems.hex_2e.hex_3e.Thm_GlobalTheory_T_hilbertCoordinateMap_bijective_of_le_affine
-- name    : GlobalTheory.T.hilbertCoordinateMap_bijective_of_le_affine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:24:07.749592+00:00
-- url     : https://prove2.me/theorems/2e3e2889-d50f-50dc-82d4-82d7cd7e8c60
-- title:
--   T: hilbert Coordinate Map bijective of le affine
-- statement:
--   The T construction uses the hilbert Coordinate Map bijective of le affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertCoordinateMapBijectiveOfLeAffineStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertCoordinateMapBijectiveOfLeAffineStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ee.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertCoordinateMapBijectiveOfLeAffine
import Definitions.hex_da.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasicIff
import Definitions.hex_56.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertCoordinateMapBijectiveOfLeAffineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbertCoordinateMap_bijective_of_le_affine : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (N r : ℕ) (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) (Z : Scheme.{0}) (y : (GlobalTheory.HilbAff.functor A B r).obj (op Z)) (W W' : Z.affineOpens), (W' : Z.Opens) ≤ W → Function.Bijective (GlobalTheory.HilbAff.coord A B e σ y W) → Function.Bijective (GlobalTheory.HilbAff.coord A B e σ y W') := by sorry
