-- Prove2me | solution 1 for GlobalTheory.T.monge_ampere_density_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:38:21.578652+00:00
-- url     : https://prove2.me/submissions/a3dc8861-d9fa-4af3-8abd-d74e9dba03e1

import Mathlib
import Definitions.hex_e4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBound
import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_d4.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBoundStatement
import Theorems.hex_8b.hex_5a.Thm_GlobalTheory_maDens_le_prod_of_levi_le_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (f : (Fin e → ℂ) → ℝ) (z : Fin e → ℂ) (c : Fin e → ℝ), ContDiffAt ℝ 2 f z → (∀ w, 0 ≤ levi f z w) → (∀ w, levi f z w ≤ ∑ k, c k * ‖w k‖ ^ 2) → maDens (fun _ => f) z ≤ (e.factorial : ℝ) * (2 / Real.pi) ^ e * ∏ k, c k := by
  first | exact @GlobalTheory.maDens_le_prod_of_levi_le_diag | exact GlobalTheory.maDens_le_prod_of_levi_le_diag | (intros; apply GlobalTheory.maDens_le_prod_of_levi_le_diag <;> assumption)
end _root_.GlobalTheory.T
