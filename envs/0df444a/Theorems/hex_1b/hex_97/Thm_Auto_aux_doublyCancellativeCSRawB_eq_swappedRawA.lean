-- Prove2me | Theorems.hex_1b.hex_97.Thm_Auto_aux_doublyCancellativeCSRawB_eq_swappedRawA
-- name    : Auto.aux_doublyCancellativeCSRawB_eq_swappedRawA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:59:59.728325+00:00
-- url     : https://prove2.me/theorems/1b970d3f-34b0-5293-a78c-736b1e5b6bd6
-- title:
--   Auto: aux doubly Cancellative CSRaw B eq swapped Raw A
-- statement:
--   The doubly-cancellative B-factor is the singly-cancellative raw A-factor for
--   the tuple with its final two entries swapped. This is used to identify the
--   B-square in `aux_doublyCancellativeCSRawB2_eq_liftPrism`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7754-L7802
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L7754-L7802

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

theorem Auto.aux_doublyCancellativeCSRawB_eq_swappedRawA (k : ℕ) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + 1) → SchwartzMap (RealVector (k + 1 + 1)) ℝ)
    (p : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)) :
    aux_doublyCancellativeCSRawB k phi F p =
      aux_singlyCancellativeCSRawA (k + 1 + 1) (k + 1) (by omega) (by omega) phi
        (fun i => F (Equiv.swap (⟨k, by omega⟩ : Fin (k + 1 + 1))
          (⟨k + 1, by omega⟩ : Fin (k + 1 + 1)) i))
        (aux_doublyCancellativeCSPairingSwap k p) := by sorry
