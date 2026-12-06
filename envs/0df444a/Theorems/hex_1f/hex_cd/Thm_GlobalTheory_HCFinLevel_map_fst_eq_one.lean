-- Prove2me | Theorems.hex_1f.hex_cd.Thm_GlobalTheory_HCFinLevel_map_fst_eq_one
-- name    : GlobalTheory.HCFinLevel.map_fst_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:02:38.030126+00:00
-- url     : https://prove2.me/theorems/1fcd9001-f00e-52cb-b270-b378b5aa4c42
-- title:
--   HCFin Level: map fst eq one
-- statement:
--   The HCFin Level construction uses the map fst eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLevelMatrixEntryIntegrality.lean#L35-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteLevelMatrixEntryIntegrality.lean#L35-L58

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
open Formalism.L2.SG.AdBridge

theorem GlobalTheory.HCFinLevel.map_fst_eq_one (I : Formalism.MainNotions.S.AutInst) (M : Matrix (Fin I.n) (Fin I.n) (AF I.F ⊗[I.F] I.E))
    (hB : ∀ v, (1 : Matrix (Fin I.n) (Fin I.n) ℂ) = (I.P v)⁻¹ * M.map (thetaV I v) * I.P v) :
    M.map (Algebra.TensorProduct.map (fstA I.F) (AlgHom.id I.F I.E)) = 1 := by sorry
