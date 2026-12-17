-- Prove2me | Theorems.hex_07.hex_32.Thm_GlobalTheory_WholeFlag_Glue_fullFrame_map_of_isUnit_det_local
-- name    : GlobalTheory.WholeFlag.Glue.fullFrame_map_of_isUnit_det_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:23:11.361147+00:00
-- url     : https://prove2.me/theorems/07326ac1-d380-5fc2-8573-be9b05136b31
-- title:
--   Glue: full Frame map of is Unit det local
-- statement:
--   The Glue construction uses the full Frame map of is Unit det local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetIsUnitOfIsotropic.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullFrameDetIsUnitOfIsotropic.lean#L18-L30

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_22.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetNeZero
import Definitions.hex_f7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameDetIsUnitOfIsotropic
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.fullFrame_map_of_isUnit_det_local {R S : Type} [CommRing R] [CommRing S] {g : ℕ} (f : R →+* S)
    (U : Matrix (Fin (g + g)) (Fin g) R) (J : Matrix (Fin (g + g)) (Fin (g + g)) R)
    (Lft : Matrix (Fin g) (Fin (g + g)) R) (hJ : IsUnit J.det) :
    (fullFrame U J Lft).map f = fullFrame (U.map f) (J.map f) (Lft.map f) := by sorry
