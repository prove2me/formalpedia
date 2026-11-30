-- Prove2me | solution 1 for GlobalTheory.DepthZeroJac.qr_mul_mul_pr_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:36:28.722043+00:00
-- url     : https://prove2.me/submissions/84866f16-e81b-43a5-a2c6-675738b6f4c1

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_6f.hex_7e.Thm_GlobalTheory_DepthZeroJac_mul_pr_apply
import Theorems.hex_55.hex_68.Thm_GlobalTheory_DepthZeroJac_qr_mul_apply
import Theorems.hex_32.hex_b5.Thm_GlobalTheory_DepthZeroJac_sub_one_of_mem_unipRad
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DepthZeroJac
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.StepData GlobalTheory.IwahoriInj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n s : ℕ} {d : Fin s → ℕ} {e : (Σ a, Fin (d a)) ≃ Fin n} {T : Finset (Fin s)}
namespace GlobalTheory.DepthZeroJac
theorem _root_.solution (hT : ∀ a b : Fin s, a ≤ b → b ∈ T → a ∈ T) {g : GL (Fin n) k}
    (hg : g ∈ unipRad k e) : qr e T k * g.val * pr e T k = 0 := by
  ext i j
  rw [mul_pr_apply, qr_mul_apply]
  split_ifs with h1 h2
  · rfl
  · have := sub_one_of_mem_unipRad hg (i := i) (j := j) (fun h => h2 (hT _ _ h.le h1))
    rwa [Matrix.sub_apply, one_apply_ne (fun e' => by subst e'; exact h2 h1), sub_zero] at this
  · rfl
end GlobalTheory.DepthZeroJac
