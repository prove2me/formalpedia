-- Prove2me | solution 1 for AnalyticReference.An.posDef_of_inv_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:27.304382+00:00
-- url     : https://prove2.me/submissions/cbceb849-c5af-4523-bc14-7eeb9d7754d5

import Mathlib
import Definitions.hex_ae.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_TraceMulReNonneg
import Theorems.hex_c7.hex_91.Thm_AnalyticReference_An_posDef_smul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open Matrix
open scoped ComplexOrder MatrixOrder
variable {r k : ℕ}
namespace AnalyticReference.An
theorem _root_.solution {Γ : Matrix (Fin r) (Fin r) ℂ} {c : ℝ} (hc : 0 < c)
    (h : (Γ⁻¹ - (c : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).PosSemidef) : Γ.PosDef := by
  have := (posDef_smul_one hc).add_posSemidef h
  rw [add_sub_cancel] at this
  exact Matrix.posDef_inv_iff.1 this
end AnalyticReference.An
