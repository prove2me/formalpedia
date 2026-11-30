-- Prove2me | Theorems.hex_23.hex_7d.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_map_sum_mulVec_of_scal
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.map_sum_mulVec_of_scal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:46.046822+00:00
-- url     : https://prove2.me/theorems/237dd922-0f3e-50f5-a34f-7f93c6df8ac4
-- title:
--   Rank Ideal: map sum mul Vec of scal
-- statement:
--   The Rank Ideal construction uses the map sum mul Vec of scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartProjectionMatrixMapMulVecOfEigenvector.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartProjectionMatrixMapMulVecOfEigenvector.lean#L24-L31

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

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.map_sum_mulVec_of_scal {ι : Type*} (s : Finset ι) (X : ι → Matrix (Fin n) (Fin n) B) (c : ι → K)
    (h : ∀ x ∈ s, (X x).map g *ᵥ v = c x • v) : (∑ x ∈ s, X x).map g *ᵥ v = (∑ x ∈ s, c x) • v := by sorry
