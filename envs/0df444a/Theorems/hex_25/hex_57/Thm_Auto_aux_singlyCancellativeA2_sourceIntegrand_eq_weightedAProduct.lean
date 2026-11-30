-- Prove2me | Theorems.hex_25.hex_57.Thm_Auto_aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct
-- name    : Auto.aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:54:03.434221+00:00
-- url     : https://prove2.me/theorems/255710d8-1faa-528e-ae12-3689c29ba7c1
-- title:
--   Auto: aux singly Cancellative A2 source Integrand eq weighted AProduct
-- statement:
--   Auxiliary pointwise source-square identification in Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_memLp_singlyCancellativeCSRawA_of_integrable_source`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5879-L5916
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5879-L5916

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

theorem Auto.aux_singlyCancellativeA2_sourceIntegrand_eq_weightedAProduct (k d : ℕ)
    (hk : 1 ≤ k) (rho : KKernel k) (phi : ℝ → ℝ)
    (F : Fin (k + 1 + d) → SchwartzMap (RealVector (k + 1 + d)) ℝ)
    (s : aux_singlyCancellativeA2GroupedSource k d) :
    aux_singlyCancellativeA2SourceKernelFactor k d rho phi s *
      aux_singlyCancellativeA2SourceCornerProduct k d hk (fun i x => F i x) s =
      aux_singlyCancellativeWeightedAIntegrand (k + 1 + d) k hk (by omega) rho phi F
        ((aux_singlyCancellativeA2SourceSquareReorder k d s).1,
          (aux_singlyCancellativeA2SourceSquareReorder k d s).2.1) *
      aux_singlyCancellativeWeightedAIntegrand (k + 1 + d) k hk (by omega) rho phi F
        ((aux_singlyCancellativeA2SourceSquareReorder k d s).1,
          (aux_singlyCancellativeA2SourceSquareReorder k d s).2.2) := by sorry
