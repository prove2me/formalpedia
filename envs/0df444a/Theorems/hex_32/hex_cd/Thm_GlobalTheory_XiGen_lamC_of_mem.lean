-- Prove2me | Theorems.hex_32.hex_cd.Thm_GlobalTheory_XiGen_lamC_of_mem
-- name    : GlobalTheory.XiGen.lamC_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:53:06.169806+00:00
-- url     : https://prove2.me/theorems/32cd25e0-17e2-5d01-9f23-b3112cd631d2
-- title:
--   Xi Gen: lam C of mem
-- statement:
--   The Xi Gen construction uses the lam C of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/XiExThetaGeneral.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/XiExThetaGeneral.lean#L44-L44

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_d5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaRelationOfIndicatorRelationSplitStatement
import Definitions.hex_43.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomLatticeVolumeCompletionSplitPlaceStatement
import Definitions.hex_bd.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddMonoidHomOfLinearRelations
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiExThetaGeneral
import Theorems.hex_ea.hex_f0.Thm_Formalism_L2_Ker_lamC_of_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.XiGen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])

theorem GlobalTheory.XiGen.lamC_of_mem {x : ℂ} (h : x ∈ TaylorLogMetric.Qbar) : TaylorLogMetric.lamC lam x = lam ⟨x, h⟩ := by sorry
