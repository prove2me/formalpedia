-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.isGenAt_scalSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:58.835397+00:00
-- url     : https://prove2.me/submissions/cccf40af-7c29-44e4-a38d-b75bcdd77163

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_3b.hex_33.Thm_GlobalTheory_ThetaFrameCompare_scal_mul
import Theorems.hex_04.hex_11.Thm_GlobalTheory_ThetaFrameCompare_scalSec_f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.ThetaFrameCompare
theorem _root_.solution {S : Type} [CommRing S] {x : Sp S ⟶ Xo.X} {s : LB.Sec (PPx x)} (hs : IsGenAt x s)
    (u : Sˣ) : IsGenAt x (scalSec x (u : S) s) := by
  intro s'
  obtain ⟨a, ha, hu⟩ := hs s'
  refine ⟨a * (u⁻¹ : Sˣ), fun i => ?_, fun b hb => ?_⟩
  · rw [scalSec_f, ← _root_.mul_assoc, ← scal_mul, Units.inv_mul_cancel_right, ha i]
  · refine (Units.eq_mul_inv_iff_mul_eq u).2 (hu _ fun i => ?_)
    rw [hb i, scalSec_f, ← _root_.mul_assoc, ← scal_mul]
end GlobalTheory.ThetaFrameCompare
