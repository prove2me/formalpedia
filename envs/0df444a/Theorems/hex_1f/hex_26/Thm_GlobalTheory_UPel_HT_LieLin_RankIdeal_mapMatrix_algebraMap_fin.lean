-- Prove2me | Theorems.hex_1f.hex_26.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_mapMatrix_algebraMap_fin
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.mapMatrix_algebraMap_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:24.640508+00:00
-- url     : https://prove2.me/theorems/1f262350-e3bf-529c-af83-15303a82ae62
-- title:
--   Rank Ideal: map Matrix algebra Map fin
-- statement:
--   The Rank Ideal construction uses the map Matrix algebra Map fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulEigenPartProjectionMatrixEqScalar.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulEigenPartProjectionMatrixEqScalar.lean#L30-L34

import Mathlib
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
import Definitions.hex_e1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulEigenPartProjectionMatrixEqScalar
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

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.mapMatrix_algebraMap_fin {B K : Type} [CommRing B] [CommRing K] (g : B →+* K) {n : ℕ} (x : B) :
    g.mapMatrix (algebraMap B (Matrix (Fin n) (Fin n) B) x) = algebraMap K (Matrix (Fin n) (Fin n) K) (g x) := by sorry
