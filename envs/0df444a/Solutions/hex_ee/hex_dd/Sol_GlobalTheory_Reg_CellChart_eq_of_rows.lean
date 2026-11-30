-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.eq_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:21:09.256367+00:00
-- url     : https://prove2.me/submissions/d1b3dfd5-474b-4ffb-90b2-a274ba37285c

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_39.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsEigenProjectorRingOfIntegers
import Definitions.hex_1c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsColsDetNeZeroOfMul
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Theorems.hex_ff.hex_ab.Thm_GlobalTheory_rank_minor_factorisation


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
open Matrix
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution {L : Type} [Field L] {n r m : ℕ} (P : Matrix (Fin n) (Fin n) L) (hr : P.rank = r) (N : L)
    (hN : N ≠ 0) (ix κ : Fin r → Fin n) (hd : (P.submatrix ix κ).det ≠ 0) (u : Matrix (Fin n) (Fin m) L)
    (hu : P * u = N • u) : u = P.submatrix id κ * (P.submatrix ix κ)⁻¹ * u.submatrix ix id := by
  have h : P.submatrix ix id * u = N • u.submatrix ix id := by
    ext i j
    have := congrFun (congrFun hu (ix i)) j
    simpa [Matrix.mul_apply] using this
  have h1 := ((GlobalTheory.rank_minor_factorisation L n r P hr ix).1 κ hd)
  have h2 : N • u = N • (P.submatrix id κ * (P.submatrix ix κ)⁻¹ * u.submatrix ix id) := by
    rw [← hu, ← Matrix.mul_smul, ← h, ← Matrix.mul_assoc, ← h1]
  exact smul_right_injective _ hN h2
end GlobalTheory.Reg.CellChart
