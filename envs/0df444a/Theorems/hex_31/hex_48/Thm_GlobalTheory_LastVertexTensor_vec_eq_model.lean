-- Prove2me | Theorems.hex_31.hex_48.Thm_GlobalTheory_LastVertexTensor_vec_eq_model
-- name    : GlobalTheory.LastVertexTensor.vec_eq_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:21:33.557463+00:00
-- url     : https://prove2.me/theorems/3148eca1-71fd-517a-add0-aeec7315f311
-- title:
--   Last Vertex Tensor: vec eq model
-- statement:
--   The Last Vertex Tensor construction uses the vec eq model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProductFunctionTotalTensorInvariantLastArrows.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProductFunctionTotalTensorInvariantLastArrows.lean#L82-L87

import Mathlib
import Definitions.hex_bc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftTheta
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_d1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColPtInvMemStdLatIff
import Definitions.hex_6f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GivenLevelInner
import Definitions.hex_ba.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColShiftVacEqSmul
import Definitions.hex_92.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacRowScalar
import Definitions.hex_14.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActOMemLatOOfHat
import Definitions.hex_31.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExpansionSumProdLastVertexMovedEqStatement
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Definitions.hex_77.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultilinearSumEqOfFunctionProductSumsEq
import Definitions.hex_fa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCColumnLatticeOfOrthonormalFrame
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_2c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProductFunctionTotalTensorInvariantLastArrows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a7.hex_d3.Thm_GlobalTheory_ExpansionInvariance_vec_eq_model
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.LastVertexTensor
open GlobalTheory.LastVertexMove
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.LastVertexTensor.vec_eq_model (S : GridChoice W U) {t : T} {p : Pair T} (d : FinDatum G t p) (h : S.Z.HasVec d) (hz : d.z = 1)
    (Tm : (WO (G.pS p) (G.pT p) → ℂ) →ₗ[ℂ] (WO (G.pS p) (G.pT p) → ℂ))
    (hT : IsPlaceModel W.ψ (symplO _ _) (heisO W.ψ _ _) d.e (stdLat S p) 1 (S.Z.vac p) Tm) : S.Z.vec d = Tm d.fn := by sorry
