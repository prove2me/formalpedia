-- Prove2me | solution 1 for UpperTheory.V.Aut.LiftRingStatement.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:45:35.132788+00:00
-- url     : https://prove2.me/submissions/6e94197b-cb68-4d74-8a76-dab17ff30acd

import Definitions.hex_ed.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_FiniteResidue
import Definitions.hex_a6.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_Bridge
import Definitions.hex_94.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_AutomorphyClauseStatement
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.Aut
namespace UpperTheory.V.Aut
namespace LiftRingStatement
theorem _root_.solution (h : LiftRingStatement) : AutomorphyClauseStatement := fun K _ _ _ hK Ω _ _ _ l _ ι c N _ e ψ o₁ hd S A F hF => by
  obtain ⟨g₁, hg, H⟩ := h K hK Ω l ι c N e ψ o₁ hd S A F hF
  exact ⟨g₁, hg, fun R _ _ _ u hu => ⟨(H R u hu).1, fun ξ r h1 h2 => ((H R u hu).2 ξ r h1 h2).aut⟩⟩
end LiftRingStatement
end UpperTheory.V.Aut
