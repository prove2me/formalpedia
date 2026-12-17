-- Prove2me | Theorems.hex_27.hex_1d.Thm_P2M_GlobalTheory_ColFockPf_pairVec_cen__06463afadfaa
-- name    : P2M_GlobalTheory_ColFockPf_pairVec_cen__06463afadfaa
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:04:20.212485+00:00
-- url     : https://prove2.me/theorems/271dd847-af46-5f11-bd14-34a9fba6afaa
-- title:
--   P2 M Global Theory Col Fock Pf pair Vec cen  06463afadfaa: P2 M Global Theory Col Fock Pf pair Vec cen  06463afadfaa
-- statement:
--   The P2 M Global Theory Col Fock Pf pair Vec cen  06463afadfaa construction uses the P2 M Global Theory Col Fock Pf pair Vec cen  06463afadfaa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnRealDatumFockCombinationLargeDepth.lean#L377-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ColumnRealDatumFockCombinationLargeDepth.lean#L377-L390

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodChangeOfMeasures
import Definitions.hex_ed.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpAttChrMu
import Definitions.hex_c0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselColumnScalarFunctionContinuousLeftInvariant
import Definitions.hex_a2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerFockMovedReal
import Definitions.hex_5d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftReductionToFockVectorsUniform
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CentralEigenThetaIsFockVectorBoundedDegree
import Definitions.hex_dc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmZeroRat
import Definitions.hex_9c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealCentreActsByCharacterOnIsotypicSlices
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_51.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralFundamentalDomainRightTranslateInvari
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_39.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealComponentCentralDefiniteUnitaryEqUnitScalar
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_e5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientSpaceEndomorphismScalarSchur
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnRealDatumFockCombinationLargeDepth
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ColFockPf

theorem P2M_GlobalTheory_ColFockPf_pairVec_cen__06463afadfaa {D : D7} {V : HSp D} (c : CoefA V) (χ : GA D V → ℂ)
    (hχ : ∀ z ∈ GinfC V, z ∈ Subgroup.center (GA D V) → ∀ w, c.ρ z⁻¹ w = χ z • w) (ξ : Module.Dual ℂ c.W)
    (Ψ : Bridge.Gf V → c.W) : HasCen V χ (pairVec c ξ Ψ) := by sorry

alias «GlobalTheory».«ColFockPf».«pairVec_cen'» := P2M_GlobalTheory_ColFockPf_pairVec_cen__06463afadfaa
