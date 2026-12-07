-- Prove2me | solution 1 for GlobalTheory.Mem.OneTuple.ker_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:05:43.191765+00:00
-- url     : https://prove2.me/submissions/4062591a-78f9-48a7-a348-8522bbdf8db8

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpIffHasInfQ
import Definitions.hex_db.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialFrameMapsBoundedStatement
import Definitions.hex_2e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllTInclTTprod
import Definitions.hex_aa.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosIsQuotInt
import Definitions.hex_b9.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerEqThetaKO
import Definitions.hex_d2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTransportGroupsCuspFormsWeilDataIsometryStatement
import Definitions.hex_87.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneTupleRowsCuspFormsIsometricThetaLifts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.OneTuple
variable {D : D7}
namespace GlobalTheory.Mem.OneTuple
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (Wf : WeilFun D ψ) (V W : HSp D) (χ χ' : IdC D) (a : ℂ) (Φ : ThS ψ V W)
    (g : GA D V) (h : GA D W) : Wf.ker V W χ χ' (a • Φ) g h = a * Wf.ker V W χ χ' Φ g h := by
  unfold WeilFun.ker
  rw [map_smul]
  rfl
end GlobalTheory.Mem.OneTuple
