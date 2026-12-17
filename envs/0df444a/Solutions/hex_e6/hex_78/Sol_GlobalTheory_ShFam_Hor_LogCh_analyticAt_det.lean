-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.analyticAt_det
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:35:59.158397+00:00
-- url     : https://prove2.me/submissions/8dbccd51-143a-48fc-a5c2-d670f035b492

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSncCoordinatesComplexPointSmoothVarietyStatement
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIndependentBasisLatticeFamilyStatement
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFibreExponentialsNearCentreStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartRescaleFrameChangeStatement
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Theorems.hex_bf.hex_bc.Thm_GlobalTheory_AnalyticMatrixEntries_analyticAt_det
import Theorems.hex_20.hex_53.Thm_GlobalTheory_InjHol_analyticAt_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {g : ℕ}
theorem _root_.solution {M : V → Matrix (Fin g) (Fin g) ℂ} {z : V}
    (h : ∀ i j, AnalyticAt ℂ (fun x => M x i j) z) : AnalyticAt ℂ (fun x => (M x).det) z := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop
