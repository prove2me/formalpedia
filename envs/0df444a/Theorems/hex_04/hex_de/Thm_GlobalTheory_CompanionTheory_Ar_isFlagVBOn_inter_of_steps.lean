-- Prove2me | Theorems.hex_04.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_isFlagVBOn_inter_of_steps
-- name    : GlobalTheory.CompanionTheory.Ar.isFlagVBOn_inter_of_steps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:41:52.433629+00:00
-- url     : https://prove2.me/theorems/04de6147-dea1-4235-88d7-8383666e17d0
-- title:
--   Ar: is Flag VBOn inter of steps
-- statement:
--   The Ar construction uses the is Flag VBOn inter of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFlagVectorBundle.lean#L193-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFlagVectorBundle.lean#L193-L244

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_f2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameOpenNeighbourhoodStatement
import Definitions.hex_dc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSubQuotientSplitStatement
import Definitions.hex_df.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtLocalOrderFractionStatement
import Definitions.hex_0f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFlagVectorBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.isFlagVBOn_inter_of_steps : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (L : Lat ξ E) (T : Set (Cpt ξ)) (g r : ℕ) (W : Submodule Ω E) (b₀ : Fin r → E), LinearIndependent Ω b₀ → (∀ k, b₀ k ∈ W) → L.IsVBOn T g W → (∀ n : ℕ, ∃ s W', (L.map (flagStep Ω b₀ n).mkQ).IsVBOn T s W') → (L.inter (Submodule.span Ω (Set.range b₀))).IsFlagVBOn T b₀ := by sorry
