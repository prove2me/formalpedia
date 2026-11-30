-- Prove2me | solution 1 for GlobalTheory.Harm.minorProd_mem_orbitSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:15:56.355052+00:00
-- url     : https://prove2.me/submissions/abda7955-0179-436b-ba01-9b4c0318a606

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_a9.hex_0c.Thm_GlobalTheory_Harm_exists_minorProd_eq_smul_colAct_basePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution {ε : T → Fin p → Fin n → K} {φ : T → Fin q → Fin n → K}
    (hp : IsPerp ε φ) : minorProd c c' ε φ ∈ orbitSpan K h c c' := by
  obtain ⟨r, g, e⟩ := exists_minorProd_eq_smul_colAct_basePoly h c c' hp
  rw [e]
  exact Submodule.smul_mem _ _ (colAct_basePoly_mem h c c' g)
end GlobalTheory.Harm
