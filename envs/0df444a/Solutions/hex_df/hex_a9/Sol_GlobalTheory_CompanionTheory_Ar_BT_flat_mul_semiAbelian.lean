-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.flat_mul_semiAbelian
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:51:28.225961+00:00
-- url     : https://prove2.me/submissions/e2e5a6d6-4a8e-4a81-a90f-9bb7bec5d65e

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_7e.hex_b4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfDiv
import Definitions.hex_e9.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerMapFlatSemiabelian
import Theorems.hex_f1.hex_f2.Thm_PositivityTheory_HtPt_Twhopf_mul_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
theorem solution : ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G],
    IsSemiAbelian G → ∀ N : ℕ, 1 ≤ N → Flat ((𝟙 G) ^ N).left := by
  exact PositivityTheory.HtPt.Twhopf.mul_flat
