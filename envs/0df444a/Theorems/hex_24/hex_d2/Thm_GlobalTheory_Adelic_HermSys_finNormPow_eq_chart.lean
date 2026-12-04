-- Prove2me | Theorems.hex_24.hex_d2.Thm_GlobalTheory_Adelic_HermSys_finNormPow_eq_chart
-- name    : GlobalTheory.Adelic.HermSys.finNormPow_eq_chart
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:23.567877+00:00
-- url     : https://prove2.me/theorems/24d2b25f-7a17-5d16-8928-4c8eeea6d0b1
-- title:
--   Herm Sys: fin Norm Pow eq chart
-- statement:
--   The Herm Sys construction uses the fin Norm Pow eq chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHeightIffOfDegreeEq.lean#L245-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHeightIffOfDegreeEq.lean#L245-L250

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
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

theorem GlobalTheory.Adelic.HermSys.finNormPow_eq_chart (v : AbsoluteValue K ℝ) (x : T.PtOver φ) {m : ℤ} (f : (lbZPow T.L m).Sec) (i : T.L.ι)
    (hi : ptOf x.1 ∈ T.L.U i) : T.finNormPow v x f =
      v (valR x.1 _ (Twist.zfun f i)) / finSize T.w φ v (fun j => valR x.1 _ ((T.b j).f i)) ^ m := by sorry
