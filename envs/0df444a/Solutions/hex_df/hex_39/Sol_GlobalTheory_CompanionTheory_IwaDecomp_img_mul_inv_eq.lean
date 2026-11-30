-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaDecomp.img_mul_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:18.692157+00:00
-- url     : https://prove2.me/submissions/08aa8baf-a6b1-48ef-a05f-fc6d6f78cbbc

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Theorems.hex_10.hex_ca.Thm_GlobalTheory_CompanionTheory_IwaDecomp_img_one
import Theorems.hex_d7.hex_fc.Thm_GlobalTheory_CompanionTheory_IwaDecomp_img_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module PositivityTheory.Rg.BcB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDecomp
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwaDecomp
theorem _root_.solution {g k : GL (Fin n) ℂ} {W : Submodule ℂ (Fin n → ℂ)} (h : img k (img g⁻¹ W) = W) :
    img (g * k⁻¹) W = W := by
  conv_lhs => rw [← h]
  rw [← img_mul, ← img_mul, show g * k⁻¹ * k * g⁻¹ = 1 by group, img_one]
end GlobalTheory.CompanionTheory.IwaDecomp
