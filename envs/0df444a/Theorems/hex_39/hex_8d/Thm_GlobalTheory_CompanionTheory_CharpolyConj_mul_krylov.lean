-- Prove2me | Theorems.hex_39.hex_8d.Thm_GlobalTheory_CompanionTheory_CharpolyConj_mul_krylov
-- name    : GlobalTheory.CompanionTheory.CharpolyConj.mul_krylov
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:31.561869+00:00
-- url     : https://prove2.me/theorems/398d5404-6171-40b9-8650-1310b92cc9ae
-- title:
--   Charpoly Conj: mul krylov
-- statement:
--   The Charpoly Conj construction uses the mul krylov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetTraceFourthProperty.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetTraceFourthProperty.lean#L28-L48

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_03.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitDetKrylovMatrixOfSeparable
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetTraceFourthProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.LeviDesc.Krylov
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CharpolyConj

theorem GlobalTheory.CompanionTheory.CharpolyConj.mul_krylov {F : Type} [CommRing F] [Nontrivial F] {r : ℕ} (y : Matrix (Fin r) (Fin r) F) (e : Fin r → F) :
    y * krylov y e = krylov y e * compan y.charpoly := by sorry
