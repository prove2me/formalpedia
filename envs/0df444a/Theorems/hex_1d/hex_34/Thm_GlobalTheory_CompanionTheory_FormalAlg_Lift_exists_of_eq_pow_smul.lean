-- Prove2me | Theorems.hex_1d.hex_34.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_of_eq_pow_smul
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_of_eq_pow_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:25.257333+00:00
-- url     : https://prove2.me/theorems/1d3499be-c400-54c8-b501-4491a8bd1fa4
-- title:
--   Lift: exists of eq pow smul
-- statement:
--   The Lift construction uses the exists of eq pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L65-L78

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {ι R : Type} [CommRing R] {A : ℤ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  {x : ι → ∀ n, A n →ₗ[R] A (n + 1)} (hx : OperatorsCommute x)

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_of_eq_pow_smul (i : ι) (hb : ∀ t, Function.Surjective (x i t)) (k : ℕ) :
    ∀ (t : ℤ) (a : A t), t = k →
    ∃ b : A 0, GrSum.of hx t a = (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of hx 0 b := by sorry
