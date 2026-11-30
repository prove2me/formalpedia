-- Prove2me | Theorems.hex_28.hex_15.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_algebraMap_map_mulVec
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.algebraMap_map_mulVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:04:43.980471+00:00
-- url     : https://prove2.me/theorems/281520b7-9cf0-5cb3-b592-824166c30c8a
-- title:
--   Rank Ideal: algebra Map map mul Vec
-- statement:
--   The Rank Ideal construction uses the algebra Map map mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartProjectionMatrixMapMulVecOfEigenvector.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartProjectionMatrixMapMulVecOfEigenvector.lean#L11-L14

import Mathlib
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
import Definitions.hex_a5.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartProjectionMatrixMapMulVecOfEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
variable {B K : Type} [CommRing B] [CommRing K] {n : ℕ} (g : B →+* K) (v : Fin n → K)

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.algebraMap_map_mulVec (x : B) :
    (algebraMap B (Matrix (Fin n) (Fin n) B) x).map g *ᵥ v = g x • v := by sorry
