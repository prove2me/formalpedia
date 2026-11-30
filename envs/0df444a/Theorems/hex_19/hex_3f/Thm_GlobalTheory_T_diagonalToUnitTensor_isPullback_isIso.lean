-- Prove2me | Theorems.hex_19.hex_3f.Thm_GlobalTheory_T_diagonalToUnitTensor_isPullback_isIso
-- name    : GlobalTheory.T.diagonalToUnitTensor_isPullback_isIso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:49:12.495352+00:00
-- url     : https://prove2.me/theorems/193f4f1d-cfc8-5572-9686-99f985bc4424
-- title:
--   T: diagonal To Unit Tensor is Pullback is Iso
-- statement:
--   The T construction uses the diagonal To Unit Tensor is Pullback is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalToUnitTensorIsPullbackIsIsoStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalToUnitTensorIsPullbackIsIsoStatement.lean#L11-L12

import Mathlib
import Definitions.hex_18.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalToUnitTensorIsPullbackIsIso
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_75.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalToUnitTensorIsPullbackIsIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diagonalToUnitTensor_isPullback_isIso : ∀ (Rg : Type) [CommRing Rg] (A : Over (Sp Rg)) (T X' : Scheme.{0}) (φ : X' ⟶ A.left) (p : X' ⟶ T) (t : T ⟶ Sp Rg), (IsPullback φ p A.hom t → IsPullback (φ ≫ GlobalTheory.HomFixUniv.θ A) p (GlobalTheory.HomFixUniv.fA A) t) ∧ GlobalTheory.HomFixUniv.θ A ≫ GlobalTheory.HomFixUniv.fA A = A.hom ∧ IsIso (GlobalTheory.HomFixUniv.θ A) := by sorry
