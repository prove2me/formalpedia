-- Prove2me | Theorems.hex_0f.hex_10.Thm_Ehrhart_BergmanJetGeodesic_real_jetLayercake_le_sum_momentTruncatedJetOrder
-- name    : Ehrhart.BergmanJetGeodesic.real_jetLayercake_le_sum_momentTruncatedJetOrder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:46.631058+00:00
-- url     : https://prove2.me/theorems/0f10d919-dbbc-49a9-9617-4d3d7dc87585
-- title:
--   Ehrhart.BergmanJetGeodesic.real_jetLayercake_le_sum_momentTruncatedJetOrder
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.BergmanJetGeodesic
open Set Function Filter MeasureTheory Module
open BergmanMonomials LatticeAsymptotics AdaptedBergmanBasis MomentOptimizer MomentFirstVariation
open MomentTargetGeodesic MomentRegularity BergmanJetBasis JetAdaptedOrthonormalBasis
open GenuineJetAdaptedBasisCounting
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
  Topology

theorem Ehrhart.BergmanJetGeodesic.real_jetLayercake_le_sum_momentTruncatedJetOrder
    {n k : ℕ} (K : CenteredBody n) (hk : 0 < k)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p : TorusCharacters.LogSpace n) (N : ℕ) :
    (N : ℝ) * (bergmanDimension K k : ℝ) -
      (((n + N).choose (n + 1) : ℕ) : ℝ) ≤
        ((∑ i : Fin (bergmanDimension K k),
          momentTruncatedJetOrder
            K hk F htransport p N i) : ℝ) := by sorry
