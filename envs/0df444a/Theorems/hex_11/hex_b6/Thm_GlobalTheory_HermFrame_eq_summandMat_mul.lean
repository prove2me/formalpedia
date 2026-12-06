-- Prove2me | Theorems.hex_11.hex_b6.Thm_GlobalTheory_HermFrame_eq_summandMat_mul
-- name    : GlobalTheory.HermFrame.eq_summandMat_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:02:36.324829+00:00
-- url     : https://prove2.me/theorems/11b63289-ac2b-5144-b4b3-7a186ec8edad
-- title:
--   Herm Frame: eq summand Mat mul
-- statement:
--   The Herm Frame construction uses the eq summand Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L38-L45

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {m m' t l n : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]

theorem GlobalTheory.HermFrame.eq_summandMat_mul (e : m' ⊕ t ≃ m) {X : Matrix m n ℂ} {X' : Matrix m' n ℂ}
    (h1 : ∀ a j, X (e (Sum.inl a)) j = X' a j) (h2 : ∀ b j, X (e (Sum.inr b)) j = 0) :
    X = summandMat e * X' := by sorry
