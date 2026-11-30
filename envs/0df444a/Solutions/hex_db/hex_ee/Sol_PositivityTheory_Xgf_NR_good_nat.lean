-- Prove2me | solution 1 for PositivityTheory.Xgf.NR.good_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:08:02.116627+00:00
-- url     : https://prove2.me/submissions/4fdf887d-457f-4d29-9932-7d954c54b58d

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
import Theorems.hex_37.hex_b7.Thm_PositivityTheory_Xgf_NR_good_mul
import Theorems.hex_72.hex_51.Thm_PositivityTheory_Xgf_NR_good_one
import Theorems.hex_90.hex_34.Thm_PositivityTheory_Xgf_NR_good_prime
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
open PositivityTheory.Xgf.NR
namespace PositivityTheory.Xgf.NR
theorem _root_.solution (n : ℕ) (hn : n ≠ 0) : Good n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simpa using good_one
  | prime p hp => exact good_prime p hp
  | mul a b ha hb =>
    have ha0 : a ≠ 0 := fun h => hn (by rw [h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hn (by rw [h, mul_zero])
    rw [Nat.cast_mul]
    exact good_mul (by exact_mod_cast ha0) (by exact_mod_cast hb0) (ha ha0) (hb hb0)
end PositivityTheory.Xgf.NR
