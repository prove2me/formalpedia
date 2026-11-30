-- Prove2me | solution 1 for Egrs75.MuFinish.egrs_two_prime_mu
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T17:43:55.481904+00:00
-- url     : https://prove2.me/submissions/e09b52d5-a781-4c0e-96bf-cd3b385eabdf

module
public import Definitions.hex_0a.hex_76.Def_LeanPool_Egrs75_DigitAtToolkit
public import Definitions.hex_e5.hex_a3.Def_LeanPool_Egrs75_ConditionThreeWindow
public import Definitions.hex_0e.hex_62.Def_LeanPool_Egrs75_AddBranch
public import Definitions.hex_4e.hex_d0.Def_LeanPool_Egrs75_MoveDigits
public import Definitions.hex_12.hex_63.Def_LeanPool_Egrs75_Reduction
public import Definitions.hex_b6.hex_4c.Def_LeanPool_Egrs75_RoundUp
public import Definitions.hex_ca.hex_31.Def_LeanPool_Egrs75_SeedWindow
public import Definitions.hex_9e.hex_8e.Def_LeanPool_Egrs75_SubtractBranch
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_2d.hex_d9.Def_LeanPool_Egrs75_MuFinish
public import Theorems.hex_a8.hex_87.Thm_Egrs75_MuFinish_align_to_crux
public import Theorems.hex_4e.hex_76.Thm_Egrs75_MuFinish_align_finish_mu
public import Theorems.hex_18.hex_2c.Thm_Egrs75_egrs_two_prime_of_crux


set_option autoImplicit true
@[expose] public section
public section
open Egrs75 Egrs75.MuFinish
open Nat
open Egrs75
open Egrs75.LeafInduction
open Egrs75.RepairDV
open Egrs75.RepairPaperfaithful
open Egrs75.P4
namespace Egrs75.MuFinish
theorem _root_.solution {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpo : Odd p) (hqo : Odd q) (hpq : p ≠ q) :
    {n : ℕ | ¬ p ∣ Nat.centralBinom n ∧ ¬ q ∣ Nat.centralBinom n}.Infinite :=
  egrs_two_prime_of_crux hp hq hpo hqo
    (align_to_crux (align_finish_mu hp hq hpo hqo hpq))
end Egrs75.MuFinish
