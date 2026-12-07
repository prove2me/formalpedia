-- Prove2me | solution 1 for GlobalTheory.CrysPrism.DpGood.fact_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:28:14.119935+00:00
-- url     : https://prove2.me/submissions/adf37c59-58a5-4688-be1b-8f1d7e185637

import Mathlib
import Definitions.hex_4e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CstSApply
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedPowerMonomialFrobeniusCongrPow
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_CrysPrism_DpGood_factorial_pow_mul
import Theorems.hex_b5.hex_77.Thm_GlobalTheory_CrysPrism_DpGood_choose_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.DpGood
namespace GlobalTheory.CrysPrism.DpGood
theorem _root_.solution (l q M : ℕ) (hl : 1 ≤ l) (hq : 1 ≤ q) (hM : l * q ≤ M) :
    ∃ G : ℕ, M.factorial = q.factorial ^ l * l * G := by
  obtain ⟨D, hD⟩ := factorial_pow_mul q (l - 1)
  obtain ⟨R, hR⟩ := Nat.factorial_dvd_factorial hM
  have h := Nat.choose_mul_factorial_mul_factorial (show q ≤ l * q by nlinarith)
  have h2 : l * q - q = (l - 1) * q := by rw [Nat.sub_mul, one_mul]
  rw [h2, hD, choose_eq l q hl hq] at h
  refine ⟨(l * q - 1).choose (q - 1) * D * R, ?_⟩
  have hl' : q.factorial ^ l = q.factorial ^ (l - 1) * q.factorial := by
    rw [← pow_succ]; congr 1; omega
  rw [hR, ← h, hl']; ring
end GlobalTheory.CrysPrism.DpGood
