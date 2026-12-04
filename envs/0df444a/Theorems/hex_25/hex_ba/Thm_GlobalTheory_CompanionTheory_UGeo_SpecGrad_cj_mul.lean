-- Prove2me | Theorems.hex_25.hex_ba.Thm_GlobalTheory_CompanionTheory_UGeo_SpecGrad_cj_mul
-- name    : GlobalTheory.CompanionTheory.UGeo.SpecGrad.cj_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T17:03:49.735282+00:00
-- url     : https://prove2.me/theorems/25ba80b9-6542-5667-a2d8-20d337753d25
-- title:
--   Spec Grad: cj mul
-- statement:
--   The Spec Grad construction uses the cj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L29-L36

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
variable {U : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.CompanionTheory.UGeo.SpecGrad.cj_mul (h1 : Uᴴ * U = 1) (d e : Fin n → ℝ) : cj U d * cj U e = cj U (fun i => d i * e i) := by sorry
