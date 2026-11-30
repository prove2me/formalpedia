-- Prove2me | Theorems.hex_01.hex_eb.Thm_GlobalTheory_UPel_HT_LieLin_RankIdeal_exists_ideal_rank_iff
-- name    : GlobalTheory.UPel.HT.LieLin.RankIdeal.exists_ideal_rank_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:51:20.454216+00:00
-- url     : https://prove2.me/theorems/01ebb7aa-b7b5-5037-acba-ef74595e6b14
-- title:
--   Rank Ideal: exists ideal rank iff
-- statement:
--   The Rank Ideal construction uses the exists ideal rank iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealGeometricRankIffOfLieCondition.lean#L17-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealGeometricRankIffOfLieCondition.lean#L17-L68

import Mathlib
import Definitions.hex_9e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatActApply
import Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitTwoMulRhoSubTr
import Definitions.hex_9a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulEigenPartProjectionMatrixEqScalarStatement
import Definitions.hex_ae.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartProjectionMatrixMapMulVecOfEigenvectorStatement
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMapIdempotentEqRankAtStalkStatement
import Definitions.hex_b4.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankIdealOfIdempotentStatement
import Definitions.hex_d6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealGeometricRankIffOfLieCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin GlobalTheory.UPel.HT.LieLin.RankIdeal
open Matrix
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLin

theorem GlobalTheory.UPel.HT.LieLin.RankIdeal.exists_ideal_rank_iff : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (B : Type) [CommRing B]
  (βB : R →+* B) (n : ℕ) (M : 𝓞 D.F →+* Matrix (Fin n) (Fin n) B),
    ∃ K₂ : Ideal B, ∀ (T : Type) [CommRing T] (f : B →+* T), lieIdeal b βB M ≤ RingHom.ker f →
      ((∀ (k : Type) [Field k] [IsAlgClosed k] (h : T →+* k) (i : Fin D.a),
          Module.finrank k (eigSub (matAct M (h.comp f)) ((h.comp (f.comp βB)).comp (b.t i))) = D.m) ↔
        K₂ ≤ RingHom.ker f) := by sorry
