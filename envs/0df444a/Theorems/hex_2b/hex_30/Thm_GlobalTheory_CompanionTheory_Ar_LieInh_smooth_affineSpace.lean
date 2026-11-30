-- Prove2me | Theorems.hex_2b.hex_30.Thm_GlobalTheory_CompanionTheory_Ar_LieInh_smooth_affineSpace
-- name    : GlobalTheory.CompanionTheory.Ar.LieInh.smooth_affineSpace
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:56:42.955802+00:00
-- url     : https://prove2.me/theorems/2b30575a-8a82-5a51-b26f-84182bec14d4
-- title:
--   Lie Inh: smooth affine Space
-- statement:
--   The Lie Inh construction uses the smooth affine Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StdSmoothMvPolynomial.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StdSmoothMvPolynomial.lean#L29-L42

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar

theorem GlobalTheory.CompanionTheory.Ar.LieInh.smooth_affineSpace (S : Scheme.{0}) (n : ℕ) :
    SmoothOfRelativeDimension n (𝔸(Fin n; S) ↘ S) := by sorry
