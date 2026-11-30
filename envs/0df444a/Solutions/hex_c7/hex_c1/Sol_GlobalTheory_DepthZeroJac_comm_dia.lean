-- Prove2me | solution 1 for GlobalTheory.DepthZeroJac.comm_dia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:14:27.967956+00:00
-- url     : https://prove2.me/submissions/c393e5b2-9186-4c31-a794-05502516d893

import Mathlib
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRegular
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Theorems.hex_77.hex_f1.Thm_GlobalTheory_DepthZeroJac_comm_pr_of_side
import Theorems.hex_79.hex_5f.Thm_GlobalTheory_DepthZeroJac_dia_ind_val
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind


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
theorem _root_.solution {c : k} (hc : c ≠ 0) {g : GL (Fin n) k}
    (hg : ∀ i j, ¬ (blk e i ∈ T ↔ blk e j ∈ T) → (g.val - 1) i j = 0) :
    g * dia e hc (ind T) = dia e hc (ind T) * g := by
  obtain ⟨h1, h2⟩ := comm_pr_of_side e T hg
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, dia_ind_val, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    h1, h2]
end GlobalTheory.DepthZeroJac
