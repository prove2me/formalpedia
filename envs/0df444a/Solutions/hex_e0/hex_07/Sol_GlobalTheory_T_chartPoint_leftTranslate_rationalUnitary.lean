-- Prove2me | solution 1 for GlobalTheory.T.chartPoint_leftTranslate_rationalUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:10:49.755283+00:00
-- url     : https://prove2.me/submissions/5ff11b9b-77ee-49a8-9f4e-89c54c305d91

import Mathlib
import Definitions.hex_e4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointLeftTranslateRationalUnitary
import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointLeftTranslateRationalUnitaryStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_TwRat_ratPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ (i : ℕ) (hi : i ≤ D.R.m) (β : (St i hi).Ch) (x x' : UA D i hi) p, ∀ γ ∈ Formalism.UG.UJ (Formalism.L2.Forms.sigD D : D.host.E →+* D.host.E) (Formalism.L2.Forms.gramN D i hi), x'.1 = ratA D.host.F γ * x.1 → IsPtAd A a i hi β x p → ∃ p', IsPtAd A a i hi β x' p') := by
  first | exact @GlobalTheory.TwRat.ratPt | exact GlobalTheory.TwRat.ratPt | (intros; apply GlobalTheory.TwRat.ratPt <;> assumption)
end _root_.GlobalTheory.T
