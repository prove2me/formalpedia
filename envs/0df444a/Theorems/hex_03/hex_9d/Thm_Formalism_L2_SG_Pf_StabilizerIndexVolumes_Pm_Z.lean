-- Prove2me | Theorems.hex_03.hex_9d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_Pm_Z
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.Pm_Z
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:53.155906+00:00
-- url     : https://prove2.me/theorems/039dbb31-190b-52fa-b975-2e296265ea79
-- title:
--   Stabilizer Index Volumes: Pm Z
-- statement:
--   The Stabilizer Index Volumes construction uses the Pm Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/SpanPerpZero.lean#L86-L91

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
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
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  {F : Formalism.MainNotions.S.FlagG S r T} {F' : Formalism.MainNotions.S.FlagG S r T'} {L : Matrix (Fin (r + 1)) (Fin (r + 1)) E}

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.Pm_Z (hL : IsUnit L.det) (hZ : IsUnit (Formalism.MainNotions.S.Zhat F F').det)
    {β : Matrix (Fin (r + 1)) (Fin (r + 1)) E} (hβ : IsUnit β.det) :
    (Pm L β).conjTranspose * Formalism.MainNotions.S.Zhat F F' * P'm F F' L β = Formalism.MainNotions.S.Zhat F F' := by sorry
