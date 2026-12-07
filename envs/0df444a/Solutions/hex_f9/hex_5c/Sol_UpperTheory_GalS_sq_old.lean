-- Prove2me | solution 1 for UpperTheory.GalS.sq_old
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:46.383542+00:00
-- url     : https://prove2.me/submissions/3339deef-cbb5-493d-9ecd-a46df44b5e1f

import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HubXTypePrimeConditions
import Definitions.hex_87.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalCompatibilityAllStatement
import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_ba.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_HubXTypePrimeConditions
import Theorems.hex_4a.hex_f5.Thm_GlobalTheory_T_local_global_compatibility_at_types
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_T_tame_descent_conditions_every_localisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open UpperTheory UpperTheory.GalS
namespace UpperTheory.GalS
theorem _root_.solution (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (hG5 : SumRepresentations.ConclusionG5 D)
    (hHG : HG D.nd D.naut i) (hr : GoodR D.nd i r) (hLgc : GlobalTheory.HubX.LgcG D) (hDZ : GlobalTheory.HubX.DepthZeroG D) : PairedCharacterCondition.SetSQ i r :=
  GlobalTheory.T.local_global_compatibility_at_types D i r hG5 hHG hr (GlobalTheory.T.tame_descent_conditions_every_localisation D i).2 (GlobalTheory.T.tame_descent_conditions_every_localisation D i).1 fun w hw hwg => ⟨hLgc i r hr w hw hwg, hDZ i w hw hwg⟩
end UpperTheory.GalS
