-- Prove2me | solution 1 for UpperTheory.GalC.Tr.galois_admissible_of_restricted_cmDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:48:13.774354+00:00
-- url     : https://prove2.me/submissions/4a4eabdc-d4b4-4e18-89bf-3d7fdd94460f

import Definitions.hex_ab.hex_86.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_Tie0CutOfTie0
import Definitions.hex_73.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_AutomorphicGaloisAdmissible
import Definitions.hex_b4.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_GaloisAdmissibleOfRestrictedCmDatum
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_f9.hex_a7.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_one
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_44.hex_13.Thm_GlobalTheory_NJoin_OnGood_mono
import Theorems.hex_9a.hex_c9.Thm_GlobalTheory_NRows_Inputs_c1
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_a1.hex_bc.Thm_UpperTheory_GalN_RelW_eq_of_unr
import Theorems.hex_e7.hex_0a.Thm_UpperTheory_GalN_RelW_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Tr
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
namespace UpperTheory.GalC.Tr
theorem _root_.solution {D : D7} {c : CutD D} (h : UpperTheory.GalS.AutomorphicGaloisAdmissible D.nd D.naut) :
    UpperTheory.GalS.AutomorphicGaloisAdmissible (cut D c).nd (cut D c).naut := fun i =>
  ⟨fun a ha π hc hr => by
    obtain ⟨ρ, c1, s, o, u, e⟩ := (h i.1).1 a ha π hc hr
    exact ⟨ρ, c1, s, fun w hw => ⟨(o w hw).dim, (o w hw).eq_of_unr, (o w hw).ine, (o w hw).mono⟩,
      fun w hw g => ⟨(u w hw g).1, (u w hw g).2.1, ⟨(u w hw g).2.2.rel.dim, (u w hw g).2.2.rel.mono, (u w hw g).2.2.rel.ine⟩,
        (u w hw g).2.2.one⟩, e⟩, (h i.1).2⟩
end UpperTheory.GalC.Tr
