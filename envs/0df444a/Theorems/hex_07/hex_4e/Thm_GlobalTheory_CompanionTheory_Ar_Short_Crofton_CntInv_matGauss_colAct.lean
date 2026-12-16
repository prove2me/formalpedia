-- Prove2me | Theorems.hex_07.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_CntInv_matGauss_colAct
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.CntInv.matGauss_colAct
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:16:40.191012+00:00
-- url     : https://prove2.me/theorems/074e8821-9469-50c9-b0cc-a68d7e8c5a94
-- title:
--   Cnt Inv: mat Gauss col Act
-- statement:
--   The Cnt Inv construction uses the mat Gauss col Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FibreCountRotationInvariant.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FibreCountRotationInvariant.lean#L89-L97

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_aa.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibreCountRotationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.CntInv
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.CntInv.matGauss_colAct {m n : ℕ}
    (V : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m)) (π : Fin m → Fin n → ℂ) :
    matGauss (colAct V π) = matGauss π := by sorry
