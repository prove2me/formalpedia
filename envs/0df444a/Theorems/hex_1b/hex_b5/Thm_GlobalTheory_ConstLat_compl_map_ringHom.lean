-- Prove2me | Theorems.hex_1b.hex_b5.Thm_GlobalTheory_ConstLat_compl_map_ringHom
-- name    : GlobalTheory.ConstLat.compl_map_ringHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:00:11.314572+00:00
-- url     : https://prove2.me/theorems/1bb50001-5723-56a5-838c-5f03f191ec52
-- title:
--   Const Lat: compl map ring Hom
-- statement:
--   The Const Lat construction uses the compl map ring Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplDetNeZeroOfIsotropic.lean#L8-L16

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_2b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplDetNeZeroOfIsotropic
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConstLat

theorem GlobalTheory.ConstLat.compl_map_ringHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : ℕ}
    (U : Matrix (Fin (g + g)) (Fin g) R) (L : Matrix (Fin g) (Fin (g + g)) R)
    (Ji : Matrix (Fin (g + g)) (Fin (g + g)) R) :
    (GlobalTheory.ConstLat.compl U L Ji).map f = GlobalTheory.ConstLat.compl (U.map f) (L.map f) (Ji.map f) := by sorry
