-- Prove2me | solution 2 for GlobalTheory.ShFam.BdArc.ArcLat.norm_mulVec_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:13:09.297036+00:00
-- url     : https://prove2.me/submissions/fac8acfc-1e37-4610-8a08-d59ae5c59014

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_f0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousLatticeVectorsAlongArc
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverPStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIndependentBasisLatticeFamilyStatement
import Definitions.hex_bf.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelLatticeRiemannFormOffBoundaryStatement
import Definitions.hex_a1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubicalWeilPairingTorsionConstHolomorphicFamilyStatement
import Definitions.hex_78.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPointStatement
import Definitions.hex_a7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TorsionCountThroughExponentialLatticeKernelStatement
import Definitions.hex_2a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDifferentiableOnTransfer
import Definitions.hex_dc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBasisRealBasisOfHolomorphicFamilyStatement
import Definitions.hex_82.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChangeStatement
import Definitions.hex_38.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousPeriodLatticeBasisArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped CategoryTheory.MonObj
set_option autoImplicit false
noncomputable section
open GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.BdArc GlobalTheory.ShFam.BdArc.ArcLat
theorem _root_.solution {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i j, ‖M i j‖ ≤ D) : ‖M *ᵥ v‖ ≤ g * D * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  calc ‖(M *ᵥ v) i‖ = ‖∑ j, M i j * v j‖ := rfl
    _ ≤ ∑ j, ‖M i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin g, D * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hD i j) (norm_le_pi_norm v j) (norm_nonneg _) hD0
    _ = g * D * ‖v‖ := by simp; ring
