-- Prove2me | Theorems.hex_15.hex_e2.Thm_GlobalTheory_CompanionTheory_UGeo_SpecGrad_aeval_intertwine
-- name    : GlobalTheory.CompanionTheory.UGeo.SpecGrad.aeval_intertwine
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:22:54.274117+00:00
-- url     : https://prove2.me/theorems/15e23edb-2cce-5dc0-81c2-1fc1bc43f2ff
-- title:
--   Spec Grad: aeval intertwine
-- statement:
--   The Spec Grad construction uses the aeval intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L12-L22

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_5f.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsGradedMatrixEigenBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo GlobalTheory.CompanionTheory.UGeo.SpecGrad
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.UGeo.SpecGrad.aeval_intertwine {R : Type*} [Ring R] [Algebra ℝ R] {X A B : R} (h : X * A = B * X)
    (p : Polynomial ℝ) : X * Polynomial.aeval A p = Polynomial.aeval B p * X := by sorry
