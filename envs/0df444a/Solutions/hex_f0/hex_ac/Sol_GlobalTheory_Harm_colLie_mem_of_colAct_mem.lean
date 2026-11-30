-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_mem_of_colAct_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:40:24.044927+00:00
-- url     : https://prove2.me/submissions/c224f820-d589-4a2e-b7c5-9545745f2a5c

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_3b.hex_3a.Thm_GlobalTheory_Harm_sum_smul_mem_of_sum_zpow_smul_mem
import Theorems.hex_dc.hex_a1.Thm_GlobalTheory_Harm_derivation_mem_of_aeval_mem
import Theorems.hex_76.hex_8d.Thm_GlobalTheory_Harm_colLie_monomial
import Theorems.hex_a6.hex_73.Thm_GlobalTheory_Harm_exists_colAct_eq_aeval
import Theorems.hex_2c.hex_6a.Thm_GlobalTheory_Harm_exists_colAct_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution {K : Type*} [Field K] [Infinite K] [Fintype κ] [DecidableEq κ]
    (W : Submodule K (Poly K T p q κ))
    (hW : ∀ g : T → GL κ K, ∀ w ∈ W, colAct K T p q κ g w ∈ W)
    (t : T) (k l : κ) {w : Poly K T p q κ} (hw : w ∈ W) : colLie K p q t k l w ∈ W := by
  classical
  by_cases hkl : k = l
  · subst hkl
    have := sum_smul_mem_of_sum_zpow_smul_mem W w.support (fun m => colWeight m t k)
      (fun m => monomial m (coeff m w)) (fun u hu => by
        obtain ⟨g, hg⟩ := exists_colAct_monomial (p := p) (q := q) t k (Units.mk0 u hu)
        have := hW g w hw
        rw [w.as_sum, map_sum] at this
        simpa only [hg, Units.val_zpow_eq_zpow_val, Units.val_mk0] using this) Int.cast
    rw [w.as_sum, map_sum]
    simpa only [colLie_monomial] using this
  · refine derivation_mem_of_aeval_mem W (colDer K p q t k l) w fun s => ?_
    obtain ⟨g, hg⟩ := exists_colAct_eq_aeval (p := p) (q := q) t hkl s
    rw [← hg]
    exact hW g w hw
end GlobalTheory.Harm
