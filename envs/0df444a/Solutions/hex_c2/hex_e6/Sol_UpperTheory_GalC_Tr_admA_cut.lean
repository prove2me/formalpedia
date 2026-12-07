-- Prove2me | solution 1 for UpperTheory.GalC.Tr.admA_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:00:05.732357+00:00
-- url     : https://prove2.me/submissions/7064d16f-e4d8-4284-ade8-2664ae73a313

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Definitions.hex_18.hex_c0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NoG4Restrict
import Definitions.hex_86.hex_84.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AdmissibleResidualTameEigenvalues
import Definitions.hex_b4.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GaloisAdmissibleOfRestrictedCmDatum
import Definitions.hex_44.hex_af.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AdmissibleSevenRestrict
import Theorems.hex_e2.hex_ea.Thm_UpperTheory_GalC_Tr_fourthAdmissible_restrictToPoints
import Theorems.hex_dc.hex_2c.Thm_UpperTheory_GalC_Tr_galois_admissible_of_restricted_cmDatum
import Theorems.hex_1a.hex_68.Thm_UpperTheory_GalC_Tr_hypO_cut
import Theorems.hex_af.hex_b8.Thm_UpperTheory_GalC_Tr_tie0_cut_of_tie0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.NRows
variable {D : D7} {c : CutD D}
namespace UpperTheory.GalC.Tr
theorem _root_.solution (h : _root_.Formalism.MainNotions.SumRepresentations.AdmAAlt D) : _root_.Formalism.MainNotions.SumRepresentations.AdmAAlt (cut D c) :=
  ⟨tie0_cut_of_tie0 h.1, hypO_cut h.2.1, fun i => h.2.2.1 i.1, _root_.UpperTheory.GalC.Tr.galois_admissible_of_restricted_cmDatum h.2.2.2.1, fun i => h.2.2.2.2.1 i.1,
    fourthAdmissible_restrictToPoints h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
end UpperTheory.GalC.Tr
