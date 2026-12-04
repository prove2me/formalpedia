-- Prove2me | Theorems.hex_47.hex_82.Thm_P2M_Formalism_L2_SG_Pf_Act_ratIotaC__755c852cb390
-- name    : P2M_Formalism_L2_SG_Pf_Act_ratIotaC__755c852cb390
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:45:53.340673+00:00
-- url     : https://prove2.me/theorems/47822cd4-8337-595e-97bd-9076d0f393b4
-- title:
--   P2 M Formalism L2 SG Pf Act rat Iota C  755c852cb390: P2 M Formalism L2 SG Pf Act rat Iota C  755c852cb390
-- statement:
--   The P2 M Formalism L2 SG Pf Act rat Iota C  755c852cb390 construction uses the P2 M Formalism L2 SG Pf Act rat Iota C  755c852cb390 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L416-L459
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RatIota.lean#L416-L459

import Mathlib
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_71.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActFrame
import Definitions.hex_a2.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IotaDictPf
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D}

theorem P2M_Formalism_L2_SG_Pf_Act_ratIotaC__755c852cb390 (Y : Full X) (u u' : D.what₂.Word)
    (s₁ s₂ : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u')) (hl : s₁.lam = s₂.lam)
    (hl' : s₁.lam' = s₂.lam') :
    IotaCompat s₁.lam (lf D (X.Fu u)) s₁.frame s₂.frame (s₂.lin * s₁.lin⁻¹) (gS D) ↔
      RatTriv u X s₁.lam (s₂.lin * s₁.lin⁻¹) := by sorry

alias «Formalism».«L2».«SG».«Pf».«Act».«ratIotaC'» := P2M_Formalism_L2_SG_Pf_Act_ratIotaC__755c852cb390
