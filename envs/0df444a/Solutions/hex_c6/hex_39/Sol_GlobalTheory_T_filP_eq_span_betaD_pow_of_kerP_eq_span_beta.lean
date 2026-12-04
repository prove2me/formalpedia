-- Prove2me | solution 1 for GlobalTheory.T.filP_eq_span_betaD_pow_of_kerP_eq_span_beta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:01:57.033652+00:00
-- url     : https://prove2.me/submissions/eb3caf38-e57e-4c60-a645-4284e90c2e39

import Mathlib
import Definitions.hex_f2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FilPEqSpanBetaDPow
import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_61.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FilPEqSpanBetaDPowStatement
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_Pst_StLat_filtration_eq_span_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Co : Core l) (ϖ : Per.Fl l), Per.kerP l = Ideal.span {beta ϖ} →
  ∀ n : ℕ, Per.FilP l n = Ideal.span {betaD ϖ ^ n} := by
  first | exact @GlobalTheory.Pst.StLat.filtration_eq_span_pow | exact GlobalTheory.Pst.StLat.filtration_eq_span_pow | (intros; apply GlobalTheory.Pst.StLat.filtration_eq_span_pow <;> assumption)
end _root_.GlobalTheory.T
