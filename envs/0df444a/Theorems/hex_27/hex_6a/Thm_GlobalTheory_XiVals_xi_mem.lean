-- Prove2me | Theorems.hex_27.hex_6a.Thm_GlobalTheory_XiVals_xi_mem
-- name    : GlobalTheory.XiVals.xi_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:41:39.142479+00:00
-- url     : https://prove2.me/theorems/276a3f99-691a-577a-ada3-7ce4cd9a1079
-- title:
--   Xi Vals: xi mem
-- statement:
--   The Xi Vals construction uses the xi mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistCharacterMemTwistFiniteValueProductSubgroup.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistCharacterMemTwistFiniteValueProductSubgroup.lean#L17-L20

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_dc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RootOfUnityThetaTwist
import Definitions.hex_33.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsColumnUnitVacuaFamilyMoved
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistCharacterMemTwistFiniteValueProductSubgroup
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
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
open GlobalTheory GlobalTheory.XiVals

theorem GlobalTheory.XiVals.xi_mem : Big fun {D} _ _ _ _ {T} _ _ _ _ _ {R} ch => ∀ (t : T) (x : (AE D)ˣ),
    Circle.toUnits (R.toLevCh.xi t x) ∈ xiVals R.toLevCh t := by sorry
