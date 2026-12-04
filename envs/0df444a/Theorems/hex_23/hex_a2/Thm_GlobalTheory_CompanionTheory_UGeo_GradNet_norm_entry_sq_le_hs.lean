-- Prove2me | Theorems.hex_23.hex_a2.Thm_GlobalTheory_CompanionTheory_UGeo_GradNet_norm_entry_sq_le_hs
-- name    : GlobalTheory.CompanionTheory.UGeo.GradNet.norm_entry_sq_le_hs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:24:03.287451+00:00
-- url     : https://prove2.me/theorems/23a2bd6a-b699-5a33-8acd-03f2e37403c5
-- title:
--   Grad Net: norm entry sq le hs
-- statement:
--   The Grad Net construction uses the norm entry sq le hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteNetOfGradedProjections.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FiniteNetOfGradedProjections.lean#L11-L18

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_6f.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteNetOfGradedProjections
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo GlobalTheory.CompanionTheory.UGeo.GradNet
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.UGeo.GradNet.norm_entry_sq_le_hs (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ^ 2 ≤ Formalism.REAL.hs M := by sorry
