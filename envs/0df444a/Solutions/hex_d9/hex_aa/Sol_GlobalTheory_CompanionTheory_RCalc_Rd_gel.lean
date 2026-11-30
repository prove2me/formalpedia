-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RCalc.Rd_gel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:01.77613+00:00
-- url     : https://prove2.me/submissions/24c268b6-9b6d-4a7e-97ff-27cb65e3d6e6

import Mathlib
import Definitions.hex_d3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjSingleApply
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_CompanionTheory_RCalc_DA_apply
import Theorems.hex_91.hex_cc.Thm_GlobalTheory_CompanionTheory_RCalc_gel_eq
import Theorems.hex_fe.hex_07.Thm_GlobalTheory_CompanionTheory_RCalc_DA_Gl_commute
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr
import Theorems.hex_c4.hex_36.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_contDiffOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RCalc
theorem _root_.solution (X : Mat n) (s : Bool) (m : ℕ) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) {g : Mat n} (hg : g ∈ GLs n) :
    Rd X (gel s m f) g = gel s m (Rd X f) g := by
  have e : res (Rd_contDiffOn X hf) = DA n V X (res hf) := Sm_ext fun y hy => by
    rw [res_apply _ hy, DA_apply _ _ hy]
    exact (Rd_congr X (fun _ h => res_apply hf h) hy).symm
  rw [Rd_congr X (gel_eq s m hf) hg, gel_eq s m (Rd_contDiffOn X hf) hg, e, ← DA_apply _ _ hg]
  have := LinearMap.congr_fun (DA_Gl_commute (V := V) X s m).eq (res hf)
  exact congrArg (fun h : Sm n V => h.1 g) this
end GlobalTheory.CompanionTheory.RCalc
