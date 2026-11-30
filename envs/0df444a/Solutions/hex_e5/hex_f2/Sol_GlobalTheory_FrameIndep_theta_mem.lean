-- Prove2me | solution 1 for GlobalTheory.FrameIndep.theta_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:50:40.226159+00:00
-- url     : https://prove2.me/submissions/15f95b20-34eb-4bc1-bd27-b32887f9ae37

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Theorems.hex_db.hex_a7.Thm_GlobalTheory_FrameIndep_isSkew_conj
import Theorems.hex_df.hex_6a.Thm_GlobalTheory_FrameIndep_trace_conj
import Theorems.hex_48.hex_06.Thm_GlobalTheory_FrameIndep_sgnMat_mul
import Theorems.hex_24.hex_49.Thm_GlobalTheory_FrameIndep_sgnMat_transpose
import Theorems.hex_48.hex_69.Thm_GlobalTheory_FrameIndep_cj_sgnMat
import Theorems.hex_96.hex_5c.Thm_GlobalTheory_FrameIndep_blk_cjW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution {ι : Type} [Fintype ι] {r p : ℕ} (Y : WW ι r)
    (hY : ∀ t, (blk Y t).trace = 0 ∧ IsSkew (sgnMat r p) (blk Y t)) (t : ι) :
    (blk (cjW (fun _ => sgnMat r p) (fun _ => sgnMat r p) Y) t).trace = 0 ∧
      IsSkew (sgnMat r p) (blk (cjW (fun _ => sgnMat r p) (fun _ => sgnMat r p) Y) t) := by
  rw [blk_cjW]
  refine ⟨by rw [trace_conj (sgnMat_mul r p)]; exact (hY t).1,
    isSkew_conj (sgnMat_mul r p) (sgnMat_mul r p) ?_ (hY t).2⟩
  rw [sgnMat_transpose, cj_sgnMat, sgnMat_mul, Matrix.one_mul]
end GlobalTheory.FrameIndep
