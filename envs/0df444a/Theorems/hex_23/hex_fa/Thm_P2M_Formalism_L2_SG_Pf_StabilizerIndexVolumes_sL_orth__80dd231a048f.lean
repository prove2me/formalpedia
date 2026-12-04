-- Prove2me | Theorems.hex_23.hex_fa.Thm_P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_orth__80dd231a048f
-- name    : P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_orth__80dd231a048f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:47:28.90727+00:00
-- url     : https://prove2.me/theorems/23fa9800-1746-5bae-ab7b-fbaf22a71b01
-- title:
--   P2 M Formalism L2 SG Pf Stabilizer Index Volumes s L orth  80dd231a048f: P2 M Formalism L2 SG Pf Stabilizer Index Volumes s L orth  80dd231a048f
-- statement:
--   The P2 M Formalism L2 SG Pf Stabilizer Index Volumes s L orth  80dd231a048f construction uses the P2 M Formalism L2 SG Pf Stabilizer Index Volumes s L orth  80dd231a048f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/VolumeIndexBCongruence.lean#L285-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/VolumeIndexBCongruence.lean#L285-L314

import Mathlib
import Definitions.hex_8c.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SESymmApply
import Definitions.hex_78.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_GramBlockUnit
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_16.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_NatSmulMem
import Definitions.hex_49.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBStable
import Definitions.hex_c0.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBBounded
import Definitions.hex_bb.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_DiagMulOfBt
import Definitions.hex_9d.hex_a8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_AtNormRep
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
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
  (F : Formalism.MainNotions.S.FlagG S r T) (F' : Formalism.MainNotions.S.FlagG S r T')

theorem P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_orth__80dd231a048f (hG : IsUnit (gramOf (gg F F')).det) {P P' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    (hP'u : Formalism.MainNotions.S.IsUpUni P') (hZu : IsUnit (Formalism.MainNotions.S.Zhat F F').conjTranspose.det)
    (hrel : P = ((Formalism.MainNotions.S.Zhat F F').conjTranspose)⁻¹ * (P'.conjTranspose)⁻¹ * (Formalism.MainNotions.S.Zhat F F').conjTranspose)
    (hPl : Formalism.MainNotions.S.IsLoUni (P'.conjTranspose)⁻¹) (x : S.V) (hx : ∀ a : Fin r, S.hT (F'.e a) x = 0) :
    sL (gg F F') (UU P P') x - x ∈ Submodule.span E (Set.range F'.e) := by sorry

alias «Formalism».«L2».«SG».«Pf».«StabilizerIndexVolumes».«sL_orth'» := P2M_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sL_orth__80dd231a048f
