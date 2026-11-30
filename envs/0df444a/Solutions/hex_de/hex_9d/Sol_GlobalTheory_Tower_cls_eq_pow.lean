-- Prove2me | solution 1 for GlobalTheory.Tower.cls_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:13:23.468363+00:00
-- url     : https://prove2.me/submissions/9bd49e92-4af3-4b98-b438-f2080addeb1c

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerClassEqImpPowRatio
import Theorems.hex_bd.hex_bc.Thm_GlobalTheory_tensor_padic_cls_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory
open TensorProduct
namespace GlobalTheory
namespace Tower
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (l : ℕ) [Fact l.Prime]
    (n : ℕ) (f f' : X.Kˣ) (h : X.cls l n f = X.cls l n f') :
    ∃ u : X.Kˣ, (f' : X.K) = f * (u : X.K) ^ (l ^ n) := by
  unfold Tower.cls at h
  rw [Submodule.Quotient.eq'] at h
  obtain ⟨u, hu⟩ := tensor_padic_cls_eq l n f f' (by simpa [neg_add_eq_sub] using h)
  exact ⟨u, by rw [hu]; push_cast; rfl⟩
end Tower
end GlobalTheory
