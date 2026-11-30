-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.IsMul.rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:55:14.45657+00:00
-- url     : https://prove2.me/submissions/de0b81e1-c741-4b8c-bda5-74ceecb75d6c

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators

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
namespace Formalism.MainNotions.LevelRaisingOperators
namespace IsMul
theorem _root_.solution {a : Module.End ℂ (SmU U E)} {f g : (Fin m → ℂ) → ℂ} (ha : IsMul a f)
    (e : ∀ x ∈ U, g x = f x) : Rep U (mulF g) a := fun φ μ h x hx => by
  rw [ha μ x hx, mulF, e x hx, h x hx]
end IsMul
end Formalism.MainNotions.LevelRaisingOperators
