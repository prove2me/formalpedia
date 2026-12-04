-- Prove2me | Theorems.hex_3f.hex_c6.Thm_GlobalTheory_CompanionTheory_UGeo_Est_nsq_eq_re
-- name    : GlobalTheory.CompanionTheory.UGeo.Est.nsq_eq_re
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:43:27.464243+00:00
-- url     : https://prove2.me/theorems/3fc602ea-a5cb-5c6c-8c48-6ac7cf8043fa
-- title:
--   Est: nsq eq re
-- statement:
--   The Est construction uses the nsq eq re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HilbertSchmidtProjectionBound.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HilbertSchmidtProjectionBound.lean#L35-L39

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_41.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBound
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UGeo GlobalTheory.CompanionTheory.UGeo.Est
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.UGeo.Est.nsq_eq_re (y : Fin n → ℂ) : nsq y = (star y ⬝ᵥ y).re := by sorry
