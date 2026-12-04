-- Prove2me | Theorems.hex_3e.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__naturality_aaf2b31fca74
-- name    : P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__naturality_aaf2b31fca74
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:16.214904+00:00
-- url     : https://prove2.me/theorems/3eb33ae6-71d8-5c06-8f3b-df42474c5793
-- title:
--   P2 M Global Theory Companion Theory Hodge Dim Shift h0  naturality aaf2b31fca74: P2 M Global Theory Companion Theory Hodge Dim Shift h0  naturality aaf2b31fca74
-- statement:
--   The P2 M Global Theory Companion Theory Hodge Dim Shift h0  naturality aaf2b31fca74 construction uses the P2 M Global Theory Companion Theory Hodge Dim Shift h0  naturality aaf2b31fca74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NaturalDegreeZeroHomologyIso.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NaturalDegreeZeroHomologyIso.lean#L31-L35

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_72.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NaturalDegreeZeroHomologyIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.DimShift
variable {R : Type} [CommRing R]

theorem P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__naturality_aaf2b31fca74 {K L : CochainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) :
    HomologicalComplex.homologyMap φ 0 ≫ h0ι L = h0ι K ≫ φ.f 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hodge».«DimShift».«h0ι_naturality» := P2M_GlobalTheory_CompanionTheory_Hodge_DimShift_h0__naturality_aaf2b31fca74
