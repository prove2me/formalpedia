-- Prove2me | Theorems.hex_1a.hex_8b.Thm_GlobalTheory_CompanionTheory_UGeo_SpecGrad_cj_neg
-- name    : GlobalTheory.CompanionTheory.UGeo.SpecGrad.cj_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:24:01.891591+00:00
-- url     : https://prove2.me/theorems/1a8b08ab-5777-5e82-8c67-c22e014e47a0
-- title:
--   Spec Grad: cj neg
-- statement:
--   The Spec Grad construction uses the cj neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsGradedMatrixEigenBound.lean#L58-L60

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

theorem GlobalTheory.CompanionTheory.UGeo.SpecGrad.cj_neg (d : Fin n → ℝ) : cj U (fun i => - d i) = - cj U d := by sorry
