-- Prove2me | Theorems.hex_1f.hex_5a.Thm_GlobalTheory_TwV_AwayTop_symm_trans_symm
-- name    : GlobalTheory.TwV.AwayTop.symm_trans_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:09:21.44687+00:00
-- url     : https://prove2.me/theorems/1f5a3383-571f-5df1-886e-71d6195ea5bb
-- title:
--   Away Top: symm trans symm
-- statement:
--   The Away Top construction uses the symm trans symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SymmTransSymm.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SymmTransSymm.lean#L25-L27

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_ab.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointDecorationAgreeBelowStatement
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeAtBadPlacesStatement
import Definitions.hex_25.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFramesCongruentOneOfSameBadPlaceComponentsStatement
import Definitions.hex_14.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SameCouplingCosetInvariantFrameCongruentOneStatement
import Definitions.hex_a6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartBaseCosetBoundedTypePrimesAndTwistStatement
import Definitions.hex_2d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorPrescribedCosetsBadPrimesFramesStatement
import Definitions.hex_d0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTypePrimeInvariantFramesCongruentOnStatement
import Definitions.hex_68.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTwistPrimeInvariantCongruentFramesStatement
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SymmTransSymm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.AwayTop

theorem GlobalTheory.TwV.AwayTop.symm_trans_symm {E : Type} [Field E] {n : ℕ} (f f₁ : Sp E n ≃ₗ[E] Sp E n) (y : Sp E n) :
    f₁.symm y = (f₁.trans f.symm).symm (f.symm y) := by sorry
