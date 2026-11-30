-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.mul_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:13:04.432473+00:00
-- url     : https://prove2.me/submissions/561a6c55-f33d-4075-a481-55df15a37e31

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution {K F : Type} [Field K] [Field F] [Algebra K F] (R : Subalgebra K F) {n r : ℕ}
    (C : Matrix (Fin n) (Fin r) F) (D : Matrix (Fin r) (Fin r) F) (hC : ∀ i j, C i j ∈ R) (hD : ∀ i j, D i j ∈ R)
    (hd : D.det⁻¹ ∈ R) (i : Fin n) (j : Fin r) : (C * D⁻¹) i j ∈ R := by
  let D' : Matrix (Fin r) (Fin r) R := fun i j => ⟨D i j, hD i j⟩
  have h : D = R.val.toRingHom.mapMatrix D' := rfl
  have hadj : ∀ i j, D.adjugate i j ∈ R := fun i j => by
    rw [h, ← RingHom.map_adjugate]
    exact (D'.adjugate i j).2
  rw [Matrix.mul_apply, Matrix.inv_def, Ring.inverse_eq_inv]
  exact R.sum_mem fun k _ => R.mul_mem (hC i k) (R.mul_mem hd (hadj k j))
end GlobalTheory.Reg.CellChart
