-- Prove2me | solution 1 for Helfgott.typeII_gen_book_free3
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-15T16:29:02.153811+00:00
-- url     : https://prove2.me/submissions/0212bcf7-ad25-4752-a1cd-b6ee2b1b859f

import Mathlib
import Definitions.hex_68.hex_de.Def_V2T40b_TIITotalGen_free
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_7d.hex_8c.Thm_Helfgott_sum_vonMangoldt_nonprime_lt_book
import Theorems.hex_2b.hex_23.Thm_Helfgott_sum_log_sq_primes_le_book_free
import Theorems.hex_cf.hex_aa.Thm_Helfgott_S1_bound_book_free2
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book

set_option maxHeartbeats 1000000

open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt moebius)
open TernaryGoldbach.MinorArcs
open Helfgott
open TernaryGoldbach.Helfgott

instance nprInputsGen : TernaryGoldbach.MinorArcs.NPRInputs :=
  ⟨fun {y} hy => Helfgott.sum_vonMangoldt_nonprime_lt_book hy⟩

instance logSqInputsGen : TernaryGoldbach.MinorArcs.LogSqInputs :=
  ⟨fun {y} hy => Helfgott.sum_log_sq_primes_le_book_free hy⟩

instance s1InputsGen : TernaryGoldbach.MinorArcs.S1Inputs :=
  ⟨fun {x U W} hx hW hU => Helfgott.S1_bound_book_free2 hx hW hU⟩

theorem typeII_eq_book (α x : ℝ) (U V : ℕ) :
    TernaryGoldbach.MinorArcs.typeII α x U V = Helfgott.typeIIbook α x U V := by
  simp only [TernaryGoldbach.MinorArcs.typeII, Helfgott.typeIIbook,
    TernaryGoldbach.MinorArcs.e_eq_ebook, TernaryGoldbach.Helfgott.eta2, Helfgott.etaTwo]

theorem solution {α x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : 0 < x) {U V : ℕ} (hU : 1 ≤ U)
    (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) {c m : ℝ} (hc1 : 1 ≤ c) (hm : 0 < m)
    (hcV : c * rexp 1 ≤ V)
    (hS2gen : ∀ W ∈ Set.Icc (V : ℝ) (x / U),
      TernaryGoldbach.MinorArcs.S2 α x (max U (x / (2 * W))) (max V (W / 2)) W ≤
      (m * x / (Nat.totient q * Real.log (W / c)) + q / Nat.totient q * (W / Real.log (W / c))) *
        TernaryGoldbach.MinorArcs.logSqSum (max V (W / 2)) W) :
    ‖typeIIbook α x U V‖ ≤
      4 * x * √(m / (2 * Nat.totient q)) * √((Real.log (x / (U * V)) + Real.log c *
        (Real.log (Real.log (x / U / c)) - Real.log (Real.log (V / c)))) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 +
          2 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U)) +
      4 * √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log c) *
        (2 * rexp 1 * √c + 4 * √(x / U / Real.log (x / U / c)))) +
      8 * 1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  haveI : Fact TernaryGoldbach.PlattGRH := ⟨WeakGoldbach.platt_grh_verification⟩
  haveI : Fact TernaryGoldbach.RamareMoebius := ⟨Helfgott.ramare_moebius_book⟩
  have h := TernaryGoldbach.MinorArcs.typeII_gen (α := α) hq hx hU hV hVU hc1 hm hcV hS2gen
  rwa [typeII_eq_book] at h
