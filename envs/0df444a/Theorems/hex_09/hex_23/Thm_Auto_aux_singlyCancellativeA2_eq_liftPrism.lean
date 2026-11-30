-- Prove2me | Theorems.hex_09.hex_23.Thm_Auto_aux_singlyCancellativeA2_eq_liftPrism
-- name    : Auto.aux_singlyCancellativeA2_eq_liftPrism
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:36:28.008663+00:00
-- url     : https://prove2.me/theorems/09232332-81fd-5657-97b0-df07738e081f
-- title:
--   Auto: aux singly Cancellative A2 eq lift Prism
-- statement:
--   Auxiliary A² identification in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It identifies the sum of the
--   weighted raw A-squares from the finite Cauchy--Schwarz step with the lifted
--   prism Brascamp--Lieb form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6788-L6823
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L6788-L6823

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

theorem Auto.aux_singlyCancellativeA2_eq_liftPrism
    (k d J : ℕ) (hJ : 1 ≤ J) (hk : 1 ≤ k)
    (rho : Fin J → KKernel k) (phi : Fin J → ℝ → ℝ)
    (hrho : ∀ j, MemW0 (rho j)) (hphi : ∀ j, MemW0 (phi j))
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ) :
    (∑ j : Fin J, ∫ p : aux_singlyCancellativeCSPairingSpace (k + 1 + d) k,
      |Real.sqrt |aux_singlyCancellativeCSRawR (k + 1 + d) k (rho j) p| *
        aux_singlyCancellativeCSRawA (k + 1 + d) k hk (by omega) (phi j) F p| ^
          (2 : ℝ)) =
      prismBrascampLiebForm (k + 1 + d) (k + 1) (by omega) (by omega)
        (singlyCancellativeLift k J rho phi) (fun i x => F i x) := by sorry
