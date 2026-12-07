-- Prove2me | Theorems.hex_35.hex_80.Thm_GlobalTheory_CompanionTheory_ModularTiling_finite_smul_mem_tile
-- name    : GlobalTheory.CompanionTheory.ModularTiling.finite_smul_mem_tile
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.703476+00:00
-- url     : https://prove2.me/theorems/358018fe-30e2-50c2-bb6c-8f9bd4357d72
-- title:
--   Modular Tiling: finite smul mem tile
-- statement:
--   The Modular Tiling construction uses the finite smul mem tile property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L80-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L80-L91

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
variable {Γ}

theorem GlobalTheory.CompanionTheory.ModularTiling.finite_smul_mem_tile [Γ.FiniteIndex] (z : ℍ) :
    {γ : Γ | (γ : SL(2, ℤ)) • z ∈ tile Γ}.Finite := by sorry
