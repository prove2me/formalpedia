-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.contDiffOn_cpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:32:31.591126+00:00
-- url     : https://prove2.me/submissions/b390dc48-e834-412f-a162-1c00bf54596e

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_bb.hex_f4.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_cpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR
variable {m : ℕ}
namespace Formalism.MainNotions.LevelRaisingOperators
theorem _root_.solution {U : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hx : ∀ x ∈ U, f x ∈ Complex.slitPlane) (t : ℂ) : ContDiffOn ℝ ∞ (fun y => f y ^ t) U := by
  intro x hxU
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z ^ t) (f x) :=
    ((analyticAt_id.cpow analyticAt_const (hx x hxU)).contDiffAt (n := ∞)).restrict_scalars ℝ
  exact h1.comp_contDiffWithinAt x (hf x hxU)
end Formalism.MainNotions.LevelRaisingOperators
