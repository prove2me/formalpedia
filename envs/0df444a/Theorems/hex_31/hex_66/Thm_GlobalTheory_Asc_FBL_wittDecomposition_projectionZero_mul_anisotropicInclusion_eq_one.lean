-- Prove2me | Theorems.hex_31.hex_66.Thm_GlobalTheory_Asc_FBL_wittDecomposition_projectionZero_mul_anisotropicInclusion_eq_one
-- name    : GlobalTheory.Asc.FBL.wittDecomposition_projectionZero_mul_anisotropicInclusion_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:21:31.222628+00:00
-- url     : https://prove2.me/theorems/31662c85-5517-5f36-ab6a-1b414395731a
-- title:
--   FBL: witt Decomposition projection Zero mul anisotropic Inclusion eq one
-- statement:
--   The FBL construction uses the witt Decomposition projection Zero mul anisotropic Inclusion eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittDecompositionProjectionZeroMulEEqZero.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittDecompositionProjectionZeroMulEEqZero.lean#L55-L56

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_09.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselGroupActionFourierBesselBasePoint
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittDecompositionProjectionZeroMulEEqZero
import Theorems.hex_d9.hex_5f.Thm_GlobalTheory_Unf_FB_wittDecomposition_projectionZero_mul_anisotropicInclusion_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.Asc GlobalTheory.Asc.FBL
variable {D : D7} {σ : ℕ}

theorem GlobalTheory.Asc.FBL.wittDecomposition_projectionZero_mul_anisotropicInclusion_eq_one (B : BesL D σ) : B.d.q0 * B.d.i₀ = 1 := by sorry
