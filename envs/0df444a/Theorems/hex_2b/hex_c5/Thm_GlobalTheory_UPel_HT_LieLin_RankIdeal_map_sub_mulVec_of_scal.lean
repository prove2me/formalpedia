-- Prove2me | Theorems.hex_2b.hex_c5.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_map_sub_mulVec_of_scal
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.map_sub_mulVec_of_scal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:05:20.473685+00:00
-- url     : https://prove2.me/theorems/2bc5fade-42e2-42f1-914f-cb0760c4fadc
-- title:
--   Rank Ideal: map sub mul Vec of scal
-- statement:
--   The Rank Ideal construction uses the map sub mul Vec of scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartProjectionMatrixMapMulVecOfEigenvector.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartProjectionMatrixMapMulVecOfEigenvector.lean#L20-L22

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

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.map_sub_mulVec_of_scal {X Y : Matrix (Fin n) (Fin n) B} {c d : K}
    (hX : X.map g *ᵥ v = c • v) (hY : Y.map g *ᵥ v = d • v) : (X - Y).map g *ᵥ v = (c - d) • v := by sorry
