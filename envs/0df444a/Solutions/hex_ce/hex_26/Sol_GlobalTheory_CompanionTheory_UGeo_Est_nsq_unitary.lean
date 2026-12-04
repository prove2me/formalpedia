-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.Est.nsq_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:51:37.469398+00:00
-- url     : https://prove2.me/submissions/bbbd084e-fb5d-4cf5-a1a9-4fb78e88767e

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_41.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HilbertSchmidtProjectionBound
import Theorems.hex_3f.hex_c6.Thm_GlobalTheory_CompanionTheory_UGeo_Est_nsq_eq_re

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
namespace GlobalTheory.CompanionTheory.UGeo.Est
theorem _root_.solution {U : Matrix (Fin n) (Fin n) ℂ} (h : Uᴴ * U = 1) (y : Fin n → ℂ) :
    nsq (U *ᵥ y) = nsq y := by
  rw [nsq_eq_re, nsq_eq_re, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]
end GlobalTheory.CompanionTheory.UGeo.Est
