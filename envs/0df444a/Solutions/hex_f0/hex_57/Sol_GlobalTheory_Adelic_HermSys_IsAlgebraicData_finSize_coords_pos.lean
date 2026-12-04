-- Prove2me | solution 1 for GlobalTheory.Adelic.HermSys.IsAlgebraicData.finSize_coords_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:07:21.882467+00:00
-- url     : https://prove2.me/submissions/085e9284-4c02-4ef8-8507-b98e1eb023d8

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Theorems.hex_bc.hex_57.Thm_GlobalTheory_Adelic_finSize_pos
import Theorems.hex_77.hex_49.Thm_GlobalTheory_Adelic_LinSys_BasePointFree_coords_ne_zero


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
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
open GlobalTheory.Adelic.HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)
variable {K : Type} [Field K] {φ : F →+* K} {σ : F →+* ℂ}
variable {T}
namespace GlobalTheory.Adelic.HermSys
namespace IsAlgebraicData
theorem _root_.solution (h : T.IsAlgebraicData) (v : AbsoluteValue K ℝ) (x : T.PtOver φ) :
    0 < finSize T.w φ v (T.coords x.1) := finSize_pos h.spans φ v (h.bpf.coords_ne_zero _)
end IsAlgebraicData
end GlobalTheory.Adelic.HermSys
