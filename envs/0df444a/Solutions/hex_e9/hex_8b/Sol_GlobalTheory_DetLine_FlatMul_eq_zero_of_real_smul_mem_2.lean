-- Prove2me | solution 2 for GlobalTheory.DetLine.FlatMul.eq_zero_of_real_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:35:52.609832+00:00
-- url     : https://prove2.me/submissions/0e5c195f-d27f-457e-b150-67c90eda5923

import Mathlib
import Definitions.hex_6c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFramedChartSnc
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_1d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDerivAt0CompLinear
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigFrameMatch
import Definitions.hex_e6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerValMulWedgeCoord
import Definitions.hex_e7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVecEquiv
import Definitions.hex_30.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsComponentSamePeriodSpaceStatement
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_03.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodsInFrameOffBoundary
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodLinearAlgebraHodgeSequenceExact
import Definitions.hex_9e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HorizontalCoordinateLatticeIsometryDetOne
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlatOfConstMulPeriodDeterminant
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.DetLine
open GlobalTheory GlobalTheory.DetLine GlobalTheory.DetLine.FlatMul
namespace GlobalTheory.DetLine.FlatMul
theorem _root_.solution {g : ℕ} (S : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology S] {z : Fin g → ℂ}
    (h : ∀ t : ℝ, t • z ∈ S) : z = 0 := by
  by_contra h0
  have hc : Countable S := countable_of_Lindelof_of_discrete
  have : Countable ℝ := Function.Injective.countable (f := fun t : ℝ => (⟨t • z, h t⟩ : S))
    fun s t e => smul_left_injective ℝ h0 (congrArg Subtype.val e)
  exact not_countable this
end GlobalTheory.DetLine.FlatMul
