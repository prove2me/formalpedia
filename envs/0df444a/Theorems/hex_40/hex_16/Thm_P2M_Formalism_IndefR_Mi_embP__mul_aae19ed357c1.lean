-- Prove2me | Theorems.hex_40.hex_16.Thm_P2M_Formalism_IndefR_Mi_embP__mul_aae19ed357c1
-- name    : P2M_Formalism_IndefR_Mi_embP__mul_aae19ed357c1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:29.448135+00:00
-- url     : https://prove2.me/theorems/40168192-837f-5189-a062-25ac05521f86
-- title:
--   P2 M Formalism Indef R Mi emb P  mul aae19ed357c1: P2 M Formalism Indef R Mi emb P  mul aae19ed357c1
-- statement:
--   The P2 M Formalism Indef R Mi emb P  mul aae19ed357c1 construction uses the P2 M Formalism Indef R Mi emb P  mul aae19ed357c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FrameMatEqGlobal.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/FrameMatEqGlobal.lean#L26-L33

import Definitions.hex_e1.hex_50.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_ExistsLeftInvOfIndep
import Definitions.hex_a5.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_VolumeCarry_VolumeTheoremTwoOfRationalFrames
import Definitions.hex_67.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqBase
import Definitions.hex_04.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthMod
import Definitions.hex_69.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_FrameMatEqGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V}

theorem P2M_Formalism_IndefR_Mi_embP__mul_aae19ed357c1 (hι : HSpace.IsIsomEmb A T ι) : embP' A T ι * frameMat T A ι = 1 := by sorry

alias «Formalism».«IndefR».«Mi».«embP'_mul» := P2M_Formalism_IndefR_Mi_embP__mul_aae19ed357c1
