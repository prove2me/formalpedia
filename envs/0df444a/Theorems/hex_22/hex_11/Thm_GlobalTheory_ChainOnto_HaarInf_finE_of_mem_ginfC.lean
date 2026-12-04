-- Prove2me | Theorems.hex_22.hex_11.Thm_GlobalTheory_ChainOnto_HaarInf_finE_of_mem_ginfC
-- name    : GlobalTheory.ChainOnto.HaarInf.finE_of_mem_ginfC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:50:34.715589+00:00
-- url     : https://prove2.me/theorems/2211cb8d-2e50-51f0-8c99-213704a4bf12
-- title:
--   Haar Inf: fin E of mem ginf C
-- statement:
--   The Haar Inf construction uses the fin E of mem ginf C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PushforwardHaarRealPointsTimesLevel.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PushforwardHaarRealPointsTimesLevel.lean#L18-L20

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ForallEventuallyFinLocIff
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MapRestrictIsHaarOfOpenProductCompactStatement
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCompactFiniteAdelicSubgroupIntegralOpenStatement
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PushforwardHaarRealPointsTimesLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
open GlobalTheory GlobalTheory.ChainOnto GlobalTheory.ChainOnto.HaarInf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.ChainOnto.HaarInf.finE_of_mem_ginfC (V : HSp D) {x : GA D V} (hx : x ∈ GinfC V) : Lev.finE V x = 1 := by sorry
