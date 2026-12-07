-- Prove2me | solution 1 for UpperTheory.GalS.Parts.p41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:11:24.222268+00:00
-- url     : https://prove2.me/submissions/01394966-1416-4ddb-b59e-754aa5721929

import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimension
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeights
import Definitions.hex_98.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeGaloisLocalWeightsDeRham
import Definitions.hex_8a.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GoodRCongr
import Definitions.hex_b9.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SplitBCOfGalIso
import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_ac.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_TraceOfCharpoly
import Definitions.hex_0a.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_ConstituentConditionAtDistinguishedPrime
import Theorems.hex_95.hex_f0.Thm_Formalism_MainNotions_SumRepresentations_At_proposition_families_iff
import Theorems.hex_99.hex_e1.Thm_Formalism_MainNotions_SumRepresentations_proposition_families_iff
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_NRows_Inputs_hypO
import Theorems.hex_14.hex_ce.Thm_GlobalTheory_NRows_Parts_h41
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Parts
open UpperTheory.GalS GlobalTheory.NRows GlobalTheory.AbsIrrConstituents Pointwise
namespace UpperTheory.GalS.Parts
theorem _root_.solution (D : D7) (t0 : SumRepresentations.tie0 D) (hO : SumRepresentations.hypO D) (a1 : SumRepresentations.adm1 D) (a2 : SumRepresentations.adm2 D) (a5 : SumRepresentations.adm5 D)
    (a : SumRepresentations.AdmAt D) : SumRepresentations.Conclusion41 D := (fun _ _ _ => (SumRepresentations.proposition_families_iff D a5 hO).2 (GlobalTheory.NRows.Parts.h41 D a)) t0 a1 a2
end UpperTheory.GalS.Parts
