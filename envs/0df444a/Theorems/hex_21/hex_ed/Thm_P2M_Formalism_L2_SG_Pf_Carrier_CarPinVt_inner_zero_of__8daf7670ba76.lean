-- Prove2me | Theorems.hex_21.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_zero_of__8daf7670ba76
-- name    : P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_zero_of__8daf7670ba76
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:44:34.821586+00:00
-- url     : https://prove2.me/theorems/21ed311e-9749-5a03-9290-5ec2682e5f1b
-- title:
--   P2 M Formalism L2 SG Pf Carrier Car Pin Vt inner zero of  8daf7670ba76: P2 M Formalism L2 SG Pf Carrier Car Pin Vt inner zero of  8daf7670ba76
-- statement:
--   The P2 M Formalism L2 SG Pf Carrier Car Pin Vt inner zero of  8daf7670ba76 construction uses the P2 M Formalism L2 SG Pf Carrier Car Pin Vt inner zero of  8daf7670ba76 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L165-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarPinVt.lean#L165-L168

import Mathlib
import Definitions.hex_05.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtCore
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinVt
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
variable {Wp Wq : InfinitePlace D.host.E → Type} [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_zero_of__8daf7670ba76 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) (h : x = 0) :
    inner ℂ x y = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«Carrier».«CarPinVt».«inner_zero_of'» := P2M_Formalism_L2_SG_Pf_Carrier_CarPinVt_inner_zero_of__8daf7670ba76
