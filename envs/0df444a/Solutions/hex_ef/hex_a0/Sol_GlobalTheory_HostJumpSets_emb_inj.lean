-- Prove2me | solution 1 for GlobalTheory.HostJumpSets.emb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:30.666624+00:00
-- url     : https://prove2.me/submissions/94fc5b13-302b-4418-9b9a-5ab78b3a884d

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_55.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_PairedCharacterCondition
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_72.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfStabilizerTrivial
import Definitions.hex_1c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InducesWAndExistsEmb
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SignsAndJumpSetsAtTypePrime
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.HostJumpSets
open AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.HostJumpSets
theorem _root_.solution (D : D7) : Function.Injective D.host.emb := by
  intro g g' h
  have h1 : D.host.sigmaOf g = D.host.sigmaOf g' :=
    AlgEquiv.ext fun x => D.host.φ₀.injective (RingHom.congr_fun h x)
  exact (D.host.gal).symm.injective h1
end GlobalTheory.HostJumpSets
