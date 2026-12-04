-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UGeo.GradNet.norm_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:02.642489+00:00
-- url     : https://prove2.me/submissions/205978c9-f357-47da-ba86-984c003102e8

import Mathlib
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_6f.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FiniteNetOfGradedProjections
import Theorems.hex_23.hex_a2.Thm_GlobalTheory_CompanionTheory_UGeo_GradNet_norm_entry_sq_le_hs
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
namespace GlobalTheory.CompanionTheory.UGeo.GradNet
theorem _root_.solution {M : Matrix (Fin n) (Fin n) ℂ} (h : Formalism.REAL.hs M ≤ n) (i j : Fin n) :
    ‖M i j‖ ≤ (n : ℝ) + 1 := by
  have h1 := (norm_entry_sq_le_hs M i j).trans h
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_contra hc
  push_neg at hc
  nlinarith
end GlobalTheory.CompanionTheory.UGeo.GradNet
