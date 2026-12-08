-- Prove2me | solution 3 for ReciprocityTheory.AnForm.A.TraceConjugationCover.hessC_eq_lv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:35.104064+00:00
-- url     : https://prove2.me/submissions/12885d24-67bc-4bbf-a334-bfb311e8e343

import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_c5.hex_26.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_ComplexHessianIsHermitianOfContDiffAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.TraceConjugationCover
open Complex Filter Topology Matrix
noncomputable section
theorem solution {D : ℕ} (f : (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) (i j : Fin D) :
    hessC f z i j = lv (fderiv ℝ (fderiv ℝ f) z) (Pi.single i 1) (Pi.single j 1) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fderiv; try unfold Pi.single; first | rfl | omega | ring | norm_num | simp_all | grind)
