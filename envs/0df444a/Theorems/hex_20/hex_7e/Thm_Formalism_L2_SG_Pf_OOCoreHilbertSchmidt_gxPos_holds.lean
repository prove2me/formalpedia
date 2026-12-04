-- Prove2me | Theorems.hex_20.hex_7e.Thm_Formalism_L2_SG_Pf_OOCoreHilbertSchmidt_gxPos_holds
-- name    : Formalism.L2.SG.Pf.OOCoreHilbertSchmidt.gxPos_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:49:31.653597+00:00
-- url     : https://prove2.me/theorems/207e25aa-1602-57b0-8bd3-09f6d81728a4
-- title:
--   OOCore Hilbert Schmidt: gx Pos holds
-- statement:
--   The OOCore Hilbert Schmidt construction uses the gx Pos holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HsNormSqEqHilbertSchmidtSq.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/HsNormSqEqHilbertSchmidtSq.lean#L132-L136

import Mathlib
import Definitions.hex_65.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_OOCore
import Definitions.hex_10.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointPf
import Definitions.hex_7d.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyCut
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
import Definitions.hex_08.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HsNormSqEqHilbertSchmidtSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OOCoreHilbertSchmidt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (u u' : D.what₂.Word)
variable (Y : Formalism.L2.SG.Full.Full X) {θ : ℝ} (C : Choice X θ) (hB : WuBessel C)
variable {D : D7} {X : HidaSetting D}

theorem Formalism.L2.SG.Pf.OOCoreHilbertSchmidt.gxPos_holds (u u' : D.what₂.Word) : GXPos (X := X) u u' := by sorry
