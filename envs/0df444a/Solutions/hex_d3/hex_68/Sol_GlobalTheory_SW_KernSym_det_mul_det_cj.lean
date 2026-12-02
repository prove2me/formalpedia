-- Prove2me | solution 1 for GlobalTheory.SW.KernSym.det_mul_det_cj
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:26:08.043551+00:00
-- url     : https://prove2.me/submissions/0b93758f-7873-4493-8887-577fc27dddcc

import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ
theorem _root_.solution {G U : Mat} (hG : G.det ≠ 0) (hU : Uᵀ * G * cj U = G) :
    U.det * (cj U).det = 1  := by
  have h1 := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
  have h2 : G.det * (U.det * (cj U).det) = G.det * 1 := by
    rw [mul_one]
    calc G.det * (U.det * (cj U).det) = U.det * G.det * (cj U).det := by ring
      _ = G.det := h1
  exact mul_left_cancel₀ hG h2

