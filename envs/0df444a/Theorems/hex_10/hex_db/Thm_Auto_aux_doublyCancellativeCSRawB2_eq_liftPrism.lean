-- Prove2me | Theorems.hex_10.hex_db.Thm_Auto_aux_doublyCancellativeCSRawB2_eq_liftPrism
-- name    : Auto.aux_doublyCancellativeCSRawB2_eq_liftPrism
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:02.404196+00:00
-- url     : https://prove2.me/theorems/10dbb422-eee1-5530-8c79-9288a682d05c
-- title:
--   Auto: aux doubly Cancellative CSRaw B2 eq lift Prism
-- statement:
--   Auxiliary B-square identification in Proposition
--   `Auto.doublyCancellativeKernel_memW0`.  It transports the B-side of the
--   finite Cauchy--Schwarz estimate to the lifted prism Brascamp--Lieb form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7961-L8015
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7961-L8015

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

theorem Auto.aux_doublyCancellativeCSRawB2_eq_liftPrism
    (k J : ℕ) (hJ : 1 ≤ J)
    (rho : Fin J → KKernel (k + 1)) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ) :
    (∑ j : Fin J,
      ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1),
        |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + 1) (k + 1) (rho j) p| *
          aux_doublyCancellativeCSRawB k (phi j) F p| ^ (2 : ℝ)) =
      prismBrascampLiebForm (k + 1 + 1) (k + 1 + 1)
        (Nat.succ_le_succ (Nat.zero_le (k + 1))) le_rfl
        (doublyCancellativeLift (k + 1 + 1) J (Nat.succ_le_succ (Nat.zero_le (k + 1))) rho phi)
        (fun i x => F (Equiv.swap (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 1 + 1))
          (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 1 + 1)) i) x) := by sorry
