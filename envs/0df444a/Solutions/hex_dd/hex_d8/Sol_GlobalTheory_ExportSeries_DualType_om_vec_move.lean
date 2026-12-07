-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DualType.om_vec_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:09.523298+00:00
-- url     : https://prove2.me/submissions/cd4f0b63-79fb-4c94-b3e8-6c9cb7831c92

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductions
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGoodStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_45.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTupleStatement
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrameStatement
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Theorems.hex_a9.hex_6e.Thm_GlobalTheory_ExportSeries_DualType_om_theta_move
import Theorems.hex_10.hex_71.Thm_GlobalTheory_ExportSeries_DualType_om_vac_base
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f3.hex_a2.Thm_GlobalTheory_ExportSeries_Base_isThetaAt_vecAt
import Theorems.hex_53.hex_78.Thm_GlobalTheory_ExportSeries_PlacesOK_isOrthSum
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_ae.hex_8a.Thm_GlobalTheory_T_mem_homLattice_iff_frameStabilizer_act_mem
import Theorems.hex_6f.hex_b6.Thm_GlobalTheory_T_schrodingerIntertwiner_schwartzBruhat_isTheta
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_VolHeckeCompare_infPart_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepLaw (ResAt UnrOff)
variable {D : D7} {S T : HSp D}
open Classical
namespace GlobalTheory.ExportSeries.DualType
theorem _root_.solution {B : Base S T} (hB : B.Good) (hS : S.SigOK) {ν : Twist D Circle} (hν : ν.Good) (hQ : B.admitted ν.Q)
    {ω : PairRep S T} (hω : B.IsWeil ν.chi ω) {g : GA D S} {h : GA D T} (hg : g ∈ GfC S) (hh : h ∈ GfC T)
    (sg : Lev.finE S g ∈ St B.F.βS) (sh : Lev.finE T h ∈ St B.F.βT)
    {φ φ' : ∀ PP : ↥ν.Q, Matrix (Fin T.rank) (Fin S.rank) (kP PP.1) → ℂ} {c' : ℂ}
    (hD : ∀ x, B.F.datumFn B.G (B.de.Q ∪ ν.Q) (B.locFn ν.Q φ') x =
      c' * B.F.datumFn B.G (B.de.Q ∪ ν.Q) (B.locFn ν.Q φ) (actO S T g h x)) :
    ω (g, h) (B.vecAt ν.Q φ') = (((vacC B ν g h : ℂˣ) : ℂ) * c') • B.vecAt ν.Q φ := by
  have hF := hB.frame
  have hsq : (halfIdem B.G.Pg (B.de.Q ∪ ν.Q)) * (halfIdem B.G.Pg (B.de.Q ∪ ν.Q)) = halfIdem B.G.Pg (B.de.Q ∪ ν.Q) :=
    hQ.1.isOrthSum.1.idem
  refine om_theta_move hω (fun Tm hT Ψ hΨ => GlobalTheory.T.schrodingerIntertwiner_schwartzBruhat_isTheta D _ hF.vac.1 S T _ _ hF.sdS hF.sdT _ hsq hQ.1.isOrthSum.1.infPart_eq _
      hF.vac.2.theta Tm hT Ψ hΨ) (Base.isThetaAt_vecAt hB hQ φ) (Base.isThetaAt_vecAt hB hQ φ')
    (GlobalTheory.T.mem_homLattice_iff_frameStabilizer_act_mem D S T _ _ _ _ hF.sdS hF.sdT hF.frS hF.frT g h sg sh) (Units.ne_zero _) (om_vac_base hB hS hν hQ hω hg hh sg sh) hD
end GlobalTheory.ExportSeries.DualType
