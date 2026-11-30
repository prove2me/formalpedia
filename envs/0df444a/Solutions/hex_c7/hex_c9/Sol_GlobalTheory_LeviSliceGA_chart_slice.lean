-- Prove2me | solution 1 for GlobalTheory.LeviSliceGA.chart_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:06:07.172553+00:00
-- url     : https://prove2.me/submissions/89721992-2ea2-4604-8256-9bd74a16d6bc

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_e3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSliceSmoothAndMatrixUnitAction
import Theorems.hex_8a.hex_31.Thm_GlobalTheory_LeviSliceGA_affA_val
import Theorems.hex_02.hex_d9.Thm_GlobalTheory_LeviSliceGA_blkGL_infGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.LeviSliceGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}
namespace GlobalTheory.LeviSliceGA
theorem _root_.solution (hr : r ≤ a) (m₁ : GA E r) (φ : GA E a → ℂ) (m₂ : GA E (a - r)) {y : Lie E (a - r)}
    (hy : y ∈ invSet E (a - r)) :
    chart (fun m : GA E (a - r) => φ (GlobalTheory.LeviGA.blkGL hr (m₁, m))) m₂ y =
      chart φ (GlobalTheory.LeviGA.blkGL hr (m₁, m₂)) (affA hr y) := by
  obtain ⟨u, hu⟩ := hy
  have e : y = toL u.val := hu.symm
  subst e
  rw [chart_val, affA_val, chart_val, ← blkGL_infGL, ← map_mul, Prod.mk_mul_mk, mul_one]
end GlobalTheory.LeviSliceGA
