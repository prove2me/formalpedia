-- Prove2me | Theorems.hex_42.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_FlagVB_exists_basis_of_frame
-- name    : GlobalTheory.CompanionTheory.Ar.FlagVB.exists_basis_of_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:38.718474+00:00
-- url     : https://prove2.me/theorems/42b2de1b-e6c5-437a-8eb1-e0d011ce074f
-- title:
--   Flag VB: exists basis of frame
-- statement:
--   The Flag VB construction uses the exists basis of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFlagVectorBundle.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFlagVectorBundle.lean#L76-L84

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagVB

theorem GlobalTheory.CompanionTheory.Ar.FlagVB.exists_basis_of_frame {Ω E : Type} [Field Ω] [AddCommGroup E] [Module Ω E] (A : Subring Ω) {m : ℕ}
    {b : Fin m → E} (hb : LinearIndependent Ω b) {M : Submodule A E} (hM : M = Submodule.span A (Set.range b)) :
    Nonempty (Module.Basis (Fin m) A M) := by sorry
