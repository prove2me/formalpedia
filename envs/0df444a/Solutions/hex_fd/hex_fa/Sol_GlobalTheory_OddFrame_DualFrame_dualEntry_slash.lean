-- Prove2me | solution 1 for GlobalTheory.OddFrame.DualFrame.dualEntry_slash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:12:01.1278+00:00
-- url     : https://prove2.me/submissions/ff79c86f-c4d7-4e17-b17e-d5e4d42b5fc0

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualOddFrameCuspForms
import Theorems.hex_67.hex_62.Thm_GlobalTheory_OddFrame_DualFrame_inv_evM_smul
import Theorems.hex_db.hex_9a.Thm_GlobalTheory_OddFrame_DualFrame_discriminant_smul
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF



set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.OddFrame GlobalTheory.OddFrame.DualFrame
variable {r : ℕ} (s : Fin r → SL(2, ℤ)) (w : Fin r → ℤ) (F : Fin r → ℍ → ℂ)
variable {s w F}
namespace GlobalTheory.OddFrame.DualFrame
theorem _root_.solution {y : SL(2, ℤ)} {π : Equiv.Perm (Fin r)} {c : Fin r → ℂ} (hcc : ∀ i, c i * c i = 1)
    (hc : ∀ i j, F j ∣[w j] (s i * y) = c i • F j ∣[w j] s (π i)) (hA : ∀ τ, (evM s w F τ).det ≠ 0)
    (i j : Fin r) : dualEntry s w F i j ∣[12 - w j] y = c i • dualEntry s w F (π i) j := by
  ext τ
  have hJ : denom (y : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  rw [ModularForm.SL_slash_apply]
  simp only [dualEntry, Pi.smul_apply, smul_eq_mul, discriminant_smul, inv_evM_smul hcc hc τ (hA τ)]
  have hJJ : denom (y : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * denom (y : GL (Fin 2) ℝ) τ ^ (-w j) *
      denom (y : GL (Fin 2) ℝ) τ ^ (-(12 - w j)) = 1 := by
    rw [← zpow_add₀ hJ, ← zpow_add₀ hJ, show (12 : ℤ) + -w j + -(12 - w j) = 0 by ring, zpow_zero]
  linear_combination (c i * ModularForm.discriminant τ * (evM s w F τ)⁻¹ j (π i)) * hJJ
end GlobalTheory.OddFrame.DualFrame
