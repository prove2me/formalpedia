-- Prove2me | solution 1 for GlobalTheory.CondTieChoice.zeta_eq_locChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:19:53.053478+00:00
-- url     : https://prove2.me/submissions/71fe260d-28f9-4d2c-8240-aa834009af53

import Mathlib
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_d5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemZpowersOfTameGen
import Definitions.hex_c7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConductorRootSubOneLengthLeTameValue
import Theorems.hex_ee.hex_10.Thm_GlobalTheory_CondTieChoice_firstTwistFactor_tameGenerator_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open GlobalTheory GlobalTheory.CondTieChoice
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {D : D7}
namespace GlobalTheory.CondTieChoice
theorem _root_.solution (i : D.nd.Loc) (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : v ∈ D.nd.Q i) :
    D.nd.zeta i v = ((D.ntw.psiL i (D.nd.gam0 i v) : (D.nd.O i)ˣ) : D.nd.O i) := by
  show ((D.nd.chi i 1 (D.nd.gam0 i v) : (D.nd.O i)ˣ) : D.nd.O i) = _
  rw [D.ntw.chi_tw i, MonoidHom.mul_apply, MonoidHom.comp_apply, firstTwistFactor_tameGenerator_eq_one i v hv, map_one, one_mul]
end GlobalTheory.CondTieChoice
