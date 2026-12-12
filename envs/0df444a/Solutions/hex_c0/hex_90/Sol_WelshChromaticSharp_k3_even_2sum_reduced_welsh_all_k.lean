-- Prove2me | solution 1 for WelshChromaticSharp.k3_even_2sum_reduced_welsh_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:09:13.142288+00:00
-- url     : https://prove2.me/submissions/a4fbe6a8-51a6-481f-8e54-344559061457

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
import Theorems.hex_47.hex_d9.Thm_WelshChromaticSharp_k3_even_regime1
import Theorems.hex_72.hex_ce.Thm_WelshChromaticSharp_k3_even_regime2
import Theorems.hex_19.hex_0b.Thm_WelshChromaticSharp_k3_even_regime3

open WelshChromaticSharp

theorem solution (k a b : Nat) (hk : 2 ≤ k) (hb : 0 < b) :
    K3mRedMinus (2 * k) a b * K3mRedPlus (2 * k) a b < K3mRed0 (2 * k) a b ^ 2 := by
  cases Nat.le_total a b with
  | inl hab => exact k3_even_regime1 k a b hk hb hab
  | inr hba =>
    cases Nat.le_total a (2 * b) with
    | inl ha2b => exact k3_even_regime2 k a b hk hb hba ha2b
    | inr h2ba => exact k3_even_regime3 k a b hk hb h2ba
