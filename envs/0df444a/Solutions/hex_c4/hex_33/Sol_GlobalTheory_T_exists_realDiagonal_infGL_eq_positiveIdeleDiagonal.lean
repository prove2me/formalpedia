-- Prove2me | solution 1 for GlobalTheory.T.exists_realDiagonal_infGL_eq_positiveIdeleDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:59:41.460465+00:00
-- url     : https://prove2.me/submissions/879273fa-0e4c-4837-acd7-709726dd3fa5

import Mathlib
import Definitions.hex_a2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealDiagonalInfGLEqPositiveIdeleDiagonal
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealDiagonalInfGLEqPositiveIdeleDiagonalStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fc.hex_ab.Thm_GlobalTheory_SiegelTorusInf_exists_diag_infGL
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (r : Fin a → ℝ) (hr : ∀ i, 0 < r i), ∃ d : GL (Fin a) (Cinf E), d.val = Matrix.diagonal (fun i => fun _ => (r i : ℂ)) ∧ diagUnits a (fun i => posIdele (K := E) (r i) (hr i)) = infGL E a d := by
  first | exact @GlobalTheory.SiegelTorusInf.exists_diag_infGL | exact GlobalTheory.SiegelTorusInf.exists_diag_infGL | (intros; apply GlobalTheory.SiegelTorusInf.exists_diag_infGL <;> assumption)
end _root_.GlobalTheory.T
