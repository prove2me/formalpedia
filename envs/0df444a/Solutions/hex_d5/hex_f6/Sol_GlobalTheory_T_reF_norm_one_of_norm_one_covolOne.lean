-- Prove2me | solution 1 for GlobalTheory.T.reF_norm_one_of_norm_one_covolOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:03:02.83972+00:00
-- url     : https://prove2.me/submissions/0e268c70-89ac-452f-8091-62a21b19897c

import Mathlib
import Definitions.hex_03.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeFunctionOnHomsNormOneCovolumeOne
import Mathlib
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapAFrPMulFrPinv
import Definitions.hex_4c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReframeFunctionOnHomsNormOneCovolumeOneStatement
import Theorems.hex_9f.hex_b4.Thm_GlobalTheory_AdSpan_ReVec_reframeFunctionOnHoms_norm_one_covolumeOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open GlobalTheory.AdSpan.ReVec
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (S T : HSp D) (b : Module.Basis (Fin S.rank) D.host.E S.V) (f : WO S T → ℂ), AllSome (fun p : Measure (WO S T) × Set (WO S T) => IsCovolOne (ratL T S) p.1 p.2) (fun p => nrm2 p.1 p.2 f = 1) → AllSome (fun p : Measure (WO (reS S b) T) × Set (WO (reS S b) T) => IsCovolOne (ratL T (reS S b)) p.1 p.2) (fun p => nrm2 p.1 p.2 (reF S T b f) = 1) := by
  first | exact @GlobalTheory.AdSpan.ReVec.reframeFunctionOnHoms_norm_one_covolumeOne | exact GlobalTheory.AdSpan.ReVec.reframeFunctionOnHoms_norm_one_covolumeOne | (intros; apply GlobalTheory.AdSpan.ReVec.reframeFunctionOnHoms_norm_one_covolumeOne <;> assumption)
end _root_.GlobalTheory.T
