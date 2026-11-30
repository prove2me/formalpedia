-- Prove2me | Theorems.hex_1d.hex_a7.Thm_Auto_aux_doublyCancellativeCSRawB2_eq_swappedRawA2
-- name    : Auto.aux_doublyCancellativeCSRawB2_eq_swappedRawA2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:09.308518+00:00
-- url     : https://prove2.me/theorems/1da71df7-1611-458c-bc64-5a8b0775cc98
-- title:
--   Auto: aux doubly Cancellative CSRaw B2 eq swapped Raw A2
-- statement:
--   Auxiliary one-summand B-square transport.  It is the change-of-variables
--   step used by `aux_doublyCancellativeCSRawB2_eq_liftPrism`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7881-L7923
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7881-L7923

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_doublyCancellativeCSRawB2_eq_swappedRawA2
    (k : ℕ) (rho : KKernel (k + 1)) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
        aux_doublyCancellativeCSRawB k phi F p| ^ (2 : ℝ)) =
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) rho p| *
          aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1)
            (Nat.succ_le_succ (Nat.zero_le k)) (Nat.le_succ (k + 1))
            phi
            (fun i => F (Equiv.swap (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 1 + 1))
              (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 1 + 1)) i)) p| ^ (2 : ℝ) := by sorry
