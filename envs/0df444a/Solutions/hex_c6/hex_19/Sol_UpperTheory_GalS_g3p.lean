-- Prove2me | solution 1 for UpperTheory.GalS.g3p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:56.213197+00:00
-- url     : https://prove2.me/submissions/1196e38f-d4b3-4236-8f73-39ea10187193

import Definitions.hex_ca.hex_ed.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TrivialLocalCondition
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_7c.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleThreePrime
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalS
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleThreePrime Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TypeLeaf (labSig FullLab)
namespace UpperTheory.GalS
theorem _root_.solution {D : D7} (h : LabelDegreeHypotheses D) : AdmissibleResidualTameEigenvalues D := fun i Sig hx hf _ => h i Sig hx hf
end UpperTheory.GalS
