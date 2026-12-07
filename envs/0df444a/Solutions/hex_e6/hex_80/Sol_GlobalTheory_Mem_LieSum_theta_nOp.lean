-- Prove2me | solution 1 for GlobalTheory.Mem.LieSum.theta_nOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:06.150362+00:00
-- url     : https://prove2.me/submissions/aff35b64-1313-46f6-b822-44537f6e9736

import Mathlib
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_df.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCcrOperatorsThetaFunctions
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepresentationOneParameterGenerator
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Definitions.hex_b7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDatumRealPlaceDerivativesAdd
import Theorems.hex_36.hex_9e.Thm_GlobalTheory_Mem_Lift_exists_isCCR_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LieSum
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Mem.LiftGen Filter
open scoped Topology Classical
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.Mem.LieSum
theorem _root_.solution {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} (h : GlobalTheory.FockCompare.Chart θ σ)
    (hψ : IsStdChar D ψ (-1)) (X : Matrix (Ix S T) (Ix S T) ℂ) (F : BB ψ S T) (hF : IsThetaFunO ψ S T F.1)
    (l : ℂ) : IsThetaFunO ψ S T (nOp (rhoV hψ σ S T) (HM S T) X F + l • F).1 := by
  obtain ⟨x, d, -, hxd⟩ := GlobalTheory.Mem.Lift.exists_isCCR_theta D θ σ h ψ hψ S T
  have h1 := ((∑ k, ∑ l, X k l • (x k * d l)) ⟨F.1, hF⟩).2
  rw [hxd X ⟨F.1, hF⟩ F rfl] at h1
  exact (thetaSub ψ S T).add_mem h1 ((thetaSub ψ S T).smul_mem l hF)
end GlobalTheory.Mem.LieSum
