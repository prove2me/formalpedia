-- Prove2me | Theorems.hex_3d.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_Arch_CocharsBC_dualMap_cast
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.dualMap_cast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:17:04.846335+00:00
-- url     : https://prove2.me/theorems/3d0c47f5-b7e7-5a2e-a8a7-def384b246cc
-- title:
--   Cochars BC: dual Map cast
-- statement:
--   The Cochars BC construction uses the dual Map cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusOverLieModelBaseChange.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusOverLieModelBaseChange.lean#L23-L26

import Mathlib
import Definitions.hex_42.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOver
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_22.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusOverLieModelBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC
open GlobalTheory.CompanionTheory.Ar.TorusModel

theorem GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.CocharsBC.dualMap_cast {L L' : Type} [Field L] [Field L'] (e : L →+* L') (n : ℤ) :
    dualMap e (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (n : L)) =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (n : L') := by sorry
