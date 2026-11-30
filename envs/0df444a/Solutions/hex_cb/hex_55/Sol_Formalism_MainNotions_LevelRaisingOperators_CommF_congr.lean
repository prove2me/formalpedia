-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.CommF.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:12:52.060562+00:00
-- url     : https://prove2.me/submissions/48e606bd-b7eb-40ea-8b79-0244c61522ed

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr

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
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set (Fin m → ℂ)}
  {f : (Fin m → ℂ) → ℂ}
variable {O O' : Op m E}
namespace Formalism.MainNotions.LevelRaisingOperators
namespace CommF
theorem _root_.solution (h : CommF U f O) (e : ∀ g, ∀ x ∈ U, O' g x = O g x) : CommF U f O' where
  loc := fun g g' e' x hx => by rw [e g x hx, e g' x hx, h.loc g g' e' x hx]
  smooth := fun g hg => (h.smooth g hg).congr (e g)
  comm := fun g hg x hx => by rw [e _ x hx, e g x hx, h.comm g hg x hx]
end CommF
end Formalism.MainNotions.LevelRaisingOperators
