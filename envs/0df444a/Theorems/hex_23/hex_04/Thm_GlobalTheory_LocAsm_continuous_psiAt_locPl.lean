-- Prove2me | Theorems.hex_23.hex_04.Thm_GlobalTheory_LocAsm_continuous_psiAt_locPl
-- name    : GlobalTheory.LocAsm.continuous_psiAt_locPl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:38:16.588044+00:00
-- url     : https://prove2.me/theorems/23043e60-2edc-5b49-a988-187e89ba62d1
-- title:
--   Loc Asm: continuous psi At loc Pl
-- statement:
--   The Loc Asm construction uses the continuous psi At loc Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlippedFiniteTensorSumProdLocalPureTensors.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlippedFiniteTensorSumProdLocalPureTensors.lean#L29-L40

import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_58.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceAtIff
import Definitions.hex_cf.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFlipStageIsTensorPlaceDepth
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFlatIntegrand
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumOverFinitePlacesUnique
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSumPureTensorOfIsTensorDepthStatement
import Definitions.hex_b7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatTensorMovedTensorFinsetSumLinearStatement
import Definitions.hex_a0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowColumnProductDataHaveVectorsStatement
import Definitions.hex_d9.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedProductFunctionEqOfLocalIdentityStatement
import Definitions.hex_3e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorLocalIdentityStatement
import Definitions.hex_cd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlippedFiniteTensorSumProdLocalPureTensors
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open GlobalTheory.FlipRun
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.LocAsm

theorem GlobalTheory.LocAsm.continuous_psiAt_locPl : Big fun {D} _ _ _ _ {T} _ _ _ _ _ _ ch => ∀ (t : T), ∀ w ∈ locPl ch.G t, Continuous (psiAt ch.W w) := by sorry
