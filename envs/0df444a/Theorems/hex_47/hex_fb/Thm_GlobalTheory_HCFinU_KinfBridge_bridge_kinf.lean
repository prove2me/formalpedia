-- Prove2me | Theorems.hex_47.hex_fb.Thm_GlobalTheory_HCFinU_KinfBridge_bridge_kinf
-- name    : GlobalTheory.HCFinU.KinfBridge.bridge_kinf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:00:45.977397+00:00
-- url     : https://prove2.me/theorems/47fb91a9-a1ef-54d3-ad26-7e3b88015808
-- title:
--   Kinf Bridge: bridge kinf
-- statement:
--   The Kinf Bridge construction uses the bridge kinf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeSelfDualHermitianExists.lean#L67-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmLatticeSelfDualHermitianExists.lean#L67-L94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_e1.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeSelfDualHermitianExists
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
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
open GlobalTheory GlobalTheory.HCFinU GlobalTheory.HCFinU.KinfBridge
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.AdBridge

theorem GlobalTheory.HCFinU.KinfBridge.bridge_kinf (I : Formalism.MainNotions.S.AutInst) (k : GlobalTheory.Dec.Kinf I) :
    At (evI I.F) (hmat I (bridgeS I I.cm.sig rfl ((fun v => (k v).1), 1)) - 1) ∧
    ∀ v (T : Matrix (Fin I.n) (Fin I.n) ℂ),
      ((I.P v)⁻¹ * T * I.P v = Formalism.REAL.Jm (I.ε v) ∨ (I.P v)⁻¹ * T * I.P v = -Formalism.REAL.Jm (I.ε v)) →
      Commute ((hmat I (bridgeS I I.cm.sig rfl ((fun v => (k v).1), 1))).map (thetaV I v)) T := by sorry
