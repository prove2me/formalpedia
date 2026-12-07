-- Prove2me | solution 1 for UpperTheory.GalS.Prod.galClose_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:17.259302+00:00
-- url     : https://prove2.me/submissions/60b0d3ca-f0e1-4e6a-a891-0123c4a52b9b

import Definitions.hex_31.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOfSamePlace
import Definitions.hex_bf.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm2OfHyp
import Definitions.hex_a1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationCrystalline
import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_UnrRecOfHasSat
import Definitions.hex_b4.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InePolOfUnr
import Definitions.hex_2a.hex_33.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_InducesOfIsInduced
import Theorems.hex_7d.hex_54.Thm_UpperTheory_GalS_Prod_galRep_rankTwo
import Theorems.hex_d3.hex_72.Thm_GlobalTheory_GalClose_purity
import Theorems.hex_d2.hex_a0.Thm_GlobalTheory_GalClose_rankOne
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_GalFirstClause_galRep_rankTwo
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_b1.hex_a8.Thm_GlobalTheory_LvT_Shared_of_eq
import Theorems.hex_73.hex_40.Thm_GlobalTheory_T_exists_galois_character_of_algebraic
import Theorems.hex_13.hex_69.Thm_UpperTheory_GalN_Ab_of_eq
import Theorems.hex_97.hex_59.Thm_UpperTheory_GalN_Aw_of_eq
import Theorems.hex_fd.hex_63.Thm_UpperTheory_GalN_CuspA_of_eq
import Theorems.hex_93.hex_0f.Thm_UpperTheory_GalN_RelA_of_eq
import Theorems.hex_5f.hex_23.Thm_UpperTheory_GalN_RelW_of_eq
import Theorems.hex_0f.hex_35.Thm_UpperTheory_GalS_RelW_of_eq
import Theorems.hex_7c.hex_65.Thm_UpperTheory_Lit_Car_CQ_of_eq
import Theorems.hex_a4.hex_42.Thm_UpperTheory_Lit_Car_Cusp_of_eq
import Theorems.hex_d9.hex_95.Thm_UpperTheory_Lit_Car_RelA_of_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.GalS UpperTheory.GalS.Prod
open GlobalTheory GlobalTheory.GalFirstClause Formalism.BasicNotions.Loc GlobalTheory.Pst GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.GalOfCusp GlobalTheory.HeckeGal
namespace UpperTheory.GalS.Prod
theorem _root_.solution (hPr : GlobalTheory.NRows.Hypotheses₂) (hC : CarU) (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D) :
    AutomorphicGaloisAdmissible D.nd D.naut := by
  intro i
  refine ⟨fun a ha π hc hr => ?_, fun a π hr => GlobalTheory.GalClose.purity hPr.clo hL D P a π hr, fun χ s hs => ?_⟩
  · rcases Nat.lt_or_ge a 2 with ha2 | ha2
    · obtain rfl : a = 1 := by omega
      obtain ⟨ρ, c, s, o, u⟩ := GlobalTheory.GalClose.rankOne hPr hL D P i π hr
      refine ⟨ρ, c, s, fun w hw => RelW.of_eq (o w hw).1, fun w hw _ => ⟨(u w hw).1, (u w hw).2.1, UpperTheory.GalN.CuspA.of_eq (u w hw).2.2⟩, fun _ w => ?_⟩
      by_cases hw : w ∈ placesOver D.host.E (D.nd.l i)
      · exact (u w hw).2.2
      · exact (o w hw).1
    · obtain ⟨ρ, c, s, o, u⟩ := galRep_rankTwo hPr.fin hC hL D P i a ha2 π hc hr
      exact ⟨ρ, c, s, o, fun w hw k => u w hw (k.resolve_left (by omega)), fun e => absurd e (by omega)⟩
  · exact GlobalTheory.T.exists_galois_character_of_algebraic hPr.fin hPr.art hPr.chA hPr.chP hL D P i χ s hs
end UpperTheory.GalS.Prod
