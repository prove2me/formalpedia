-- Prove2me | solution 1 for GlobalTheory.RawLift.exists_swSetup_of_weilExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:16:32.317267+00:00
-- url     : https://prove2.me/submissions/eb9c3ac0-4f2f-4a5a-afcc-bc5b1b57a014

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_14.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicFormsHyp
import Definitions.hex_c0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsCart
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_22.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWeilDatumOOneOfRankZero
import Theorems.hex_70.hex_94.Thm_GlobalTheory_RawLift_exists_swSetup
import Theorems.hex_87.hex_16.Thm_GlobalTheory_RawLift_exists_hecke_resEta
import Theorems.hex_f3.hex_f0.Thm_GlobalTheory_Ker_exists_infFam_and_stdChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RawLift
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {χV χW : (AE D)ˣ →* Circle}
  {om : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)}
namespace GlobalTheory.RawLift
theorem _root_.solution (hex : Formalism.IndefR.AutomorphicFormsHyp.WeilExistsO D) (V W : HSp D) (hs : V.SigOK) (hp : V.IsPosDef)
    (hb : 2 * W.rank < V.rank) :
    ∃ ψ χV χW om νV 𝓗 νW 𝓖 μ 𝓕 fr, SWSetup ψ V W χV χW om νV 𝓗 νW 𝓖 μ 𝓕 fr := by
  obtain ⟨-, ψ, hψ⟩ := GlobalTheory.Ker.exists_infFam_and_stdChar D
  obtain ⟨χV, a1, a2⟩ := exists_hecke_resEta D V.rank
  obtain ⟨χW, b1, b2⟩ := exists_hecke_resEta D W.rank
  obtain ⟨om, hom⟩ := hex ψ V W χV χW hψ a1 b1 a2 b2
  exact ⟨ψ, χV, χW, om, exists_swSetup hom hs hp hb⟩
end GlobalTheory.RawLift
