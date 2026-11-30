-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.dbar_real_smul_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:23:47.618955+00:00
-- url     : https://prove2.me/submissions/e2c00a43-40f6-4fc5-ac50-b490d796df4f

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar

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
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (f : E → ℂ) (b v : E) (r : ℝ) :
    d01 f b (r • v) = r • d01 f b v := by
  simp only [d01, smul_comm Complex.I r v, map_smul, smul_eq_mul, Complex.real_smul]; ring
end GlobalTheory.TorsionForm.Pullback
