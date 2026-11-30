-- Prove2me | solution 1 for HeightCancellation.C4.grN_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:38:40.290116+00:00
-- url     : https://prove2.me/submissions/75d26b02-ffaa-414a-af24-60adca23f1a3

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Theorems.hex_94.hex_2b.Thm_HeightCancellation_C4_jacobi_lead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
namespace HeightCancellation.C4
theorem _root_.solution {q : ℕ} (O : Matrix (Fin q) (Fin q) ℂ) (hO : O.PosDef) {k l : ℕ} (e : k + l + 1 = q) :
    (grN (revDual O) l)⁻¹ = grN O k := by
  have h0 : O.det.re ≠ 0 := (Complex.pos_iff.1 hO.det_pos).1.ne'
  unfold grN
  rw [← jacobi_lead O hO (k := k + 1) (l := l) (by omega), ← jacobi_lead O hO (k := k) (l := l + 1) (by omega),
    mul_div_mul_left _ _ h0, ← Real.sqrt_inv, inv_div]
end HeightCancellation.C4
