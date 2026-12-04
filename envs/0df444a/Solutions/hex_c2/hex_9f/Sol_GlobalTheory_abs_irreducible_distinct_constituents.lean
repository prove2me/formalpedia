-- Prove2me | solution 1 for GlobalTheory.abs_irreducible_distinct_constituents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:23.046652+00:00
-- url     : https://prove2.me/submissions/9e54e221-6bc2-4326-b37f-35cba83b416f

import Mathlib
import Definitions.hex_74.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_31.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrrDistinctConstituentsAfterExtensionStatement
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_e7.Thm_GlobalTheory_T_absIrr_distinct_constituents_after_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7), SumRepresentations.Conclusion41 D → GlobalTheory.SplitCoef.OSplit D → ∀ (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → AbsIrreducibleDistinct D i r := by
  intro D h32 hS i r hr
  obtain ⟨K', hK', hA, _, hK⟩ := (((h32 i).2.2 r hr).2.2.1).1
  exact GlobalTheory.T.absIrr_distinct_constituents_after_extension D i r (hS i) hr K' (algebraMap (Kf D.nd i) K') (fun x => (hK x).2)
end GlobalTheory
