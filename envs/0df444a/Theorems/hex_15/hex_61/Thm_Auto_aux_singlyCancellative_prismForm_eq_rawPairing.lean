-- Prove2me | Theorems.hex_15.hex_61.Thm_Auto_aux_singlyCancellative_prismForm_eq_rawPairing
-- name    : Auto.aux_singlyCancellative_prismForm_eq_rawPairing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:16.485745+00:00
-- url     : https://prove2.me/theorems/15612758-7b9c-4498-922f-3bef4efe6c9b
-- title:
--   Auto: aux singly Cancellative prism Form eq raw Pairing
-- statement:
--   The exact raw outer-pairing expansion of the singly-cancellative prism form.
--   It combines the manuscript's Fubini substitutions and is used directly by
--   `singlyCancellativeCauchySchwarz_bound`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4118-L4133
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L4118-L4133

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

theorem Auto.aux_singlyCancellative_prismForm_eq_rawPairing
    (n k J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k) (hkn : k ≤ n)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn (singlyCancellativeKernel k J rho phi)
      (fun i x => F i x) =
    ∑ j, ∫ p : aux_singlyCancellativeCSPairingSpace n k,
      aux_singlyCancellativeCSRawR n k (rho j) p *
        aux_singlyCancellativeCSRawA n k hk hkn (phi j) F p *
          aux_singlyCancellativeCSRawB n k hk hkn F p := by sorry
