-- Prove2me | solution 1 for GlobalTheory.T.weil_deligne_above
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:06:43.224895+00:00
-- url     : https://prove2.me/submissions/ee1e1bb2-54a9-4db6-a5a7-a849a45bbd61

import Mathlib
import Definitions.hex_2a.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneAbove
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_65.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilDeligneAboveStatement
import Theorems.hex_dc.hex_dd.Thm_GlobalTheory_WDAboveProof_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm1 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → WDAbove D := by
  first | exact @GlobalTheory.WDAboveProof.main | exact GlobalTheory.WDAboveProof.main | (intros; apply GlobalTheory.WDAboveProof.main <;> assumption)
