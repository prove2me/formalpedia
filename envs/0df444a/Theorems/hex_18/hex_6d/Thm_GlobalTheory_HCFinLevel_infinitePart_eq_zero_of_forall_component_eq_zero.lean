-- Prove2me | Theorems.hex_18.hex_6d.Thm_GlobalTheory_HCFinLevel_infinitePart_eq_zero_of_forall_component_eq_zero
-- name    : GlobalTheory.HCFinLevel.infinitePart_eq_zero_of_forall_component_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:01:07.906709+00:00
-- url     : https://prove2.me/theorems/186d54ee-6801-55aa-a968-e7bea73f6626
-- title:
--   HCFin Level: infinite Part eq zero of forall component eq zero
-- statement:
--   The HCFin Level construction uses the infinite Part eq zero of forall component eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLevelMatrixEntryIntegrality.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLevelMatrixEntryIntegrality.lean#L19-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_2d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLevelMatrixEntryIntegrality
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HCFinLevel
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem GlobalTheory.HCFinLevel.infinitePart_eq_zero_of_forall_component_eq_zero (I : Formalism.MainNotions.S.AutInst) (z : AF I.F ⊗[I.F] I.E)
    (hz : ∀ v, Formalism.L2.SG.AdBridge.thetaV I v z = 0) :
    Algebra.TensorProduct.map (fstA I.F) (AlgHom.id I.F I.E) z = 0 := by sorry
