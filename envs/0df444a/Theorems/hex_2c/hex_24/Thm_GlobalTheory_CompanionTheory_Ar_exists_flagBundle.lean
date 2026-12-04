-- Prove2me | Theorems.hex_2c.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_exists_flagBundle
-- name    : GlobalTheory.CompanionTheory.Ar.exists_flagBundle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:02:17.272134+00:00
-- url     : https://prove2.me/theorems/2c240a36-0577-5bed-b02b-196830b2e6dd
-- title:
--   Ar: exists flag Bundle
-- statement:
--   The Ar construction uses the exists flag Bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsModelVectorBundles.lean#L23-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsModelVectorBundles.lean#L23-L59

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_cc.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModelStatement
import Definitions.hex_69.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegularStatement
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_61.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagOverGenericFieldStatement
import Definitions.hex_8a.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGeneratorsStatement
import Definitions.hex_a1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameViaTwistedGeneratorsStatement
import Definitions.hex_a5.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FunctionFieldRatioGeneratorsStatement
import Definitions.hex_1f.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatrixChartRatiosStatement
import Definitions.hex_b7.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDominatingSurjectiveStatement
import Definitions.hex_a3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelLeftStatement
import Definitions.hex_b2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelRightStatement
import Definitions.hex_bd.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsModelVectorBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.exists_flagBundle : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (κ : Type) [Finite κ] (x : κ → Ω) (S : Type) [Fintype S] (r : S → ℕ) (V : S → Submodule Ω E) (L : S → Lat ξ E), CoordTie ℤ ξ x → (∀ q : X, genPt ξ ⤳ q) → (∀ s, (L s).IsVB (r s) (V s)) → ∃ (X' : Scheme.{0}) (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X) (N : ℕ) (x' : Fin (N + 1) → Ω') (b : ∀ s, Fin (r s) → TensorProduct Ω Ω' E), CoordTie ℤ ξ' x' ∧ (∀ q : X', genPt ξ' ⤳ q) ∧ GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ f (algebraMap Ω Ω') ∧ Smooth f ∧ Function.Surjective f ∧ IsGenericFlag (Ω' := Ω') (TensorProduct.mk Ω Ω' E 1).toAddMonoidHom V b 1 ∧ ∀ s, ((L s).pull ξ' f (TensorProduct.mk Ω Ω' E 1).toAddMonoidHom).IsFlagVBOn Set.univ (b s) := by sorry
