-- Prove2me | solution 1 for GlobalTheory.T.finrank_matricesLoweringFiltrationBy_eq_succ_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:30.17077+00:00
-- url     : https://prove2.me/submissions/62bfce36-8733-4cbb-a1ac-dab01c1183cc

import Mathlib
import Definitions.hex_2d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAdd
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_b8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAddStatement
import Theorems.hex_c1.hex_74.Thm_GlobalTheory_RadCov_finrank_lowers_eq_succ_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n m : ℕ) (W : ℕ → Submodule ℂ (Fin n → ℂ)) (r : ℕ → ℕ) (U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ), Biorth r m U (fun b => (U b)ᴴ) → (∀ k y, y ∈ W k ↔ ∀ b, k ≤ b → (U b)ᴴ *ᵥ y = 0) → ∀ c, Module.finrank ℂ (lowers W c) = Module.finrank ℂ (lowers W (c + 1)) + ∑ b ∈ Finset.range m, r b * r (b + c + 1) := by
  first | exact @GlobalTheory.RadCov.finrank_lowers_eq_succ_add | exact GlobalTheory.RadCov.finrank_lowers_eq_succ_add | (intros; apply GlobalTheory.RadCov.finrank_lowers_eq_succ_add <;> assumption)
end _root_.GlobalTheory.T
