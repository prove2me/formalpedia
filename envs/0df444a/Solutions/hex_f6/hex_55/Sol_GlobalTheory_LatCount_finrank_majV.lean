-- Prove2me | solution 1 for GlobalTheory.LatCount.finrank_majV
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:10:01.007902+00:00
-- url     : https://prove2.me/submissions/cb2b057b-ed16-4d14-acc4-acd4dcc5e6f4

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
import Definitions.hex_a2.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSelfDualLatticeBoundedMajorantLe
import Theorems.hex_b1.hex_80.Thm_GlobalTheory_LatCount_card_cmType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.LatCount
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x : Frame X.Ψ r)
theorem solution : Module.finrank ℝ (MajV X x) = 2 * fdeg E * r := by
  change Module.finrank ℝ (↥X.Ψ → Fin r → ℂ) = _
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, card_cmType]
  ring
