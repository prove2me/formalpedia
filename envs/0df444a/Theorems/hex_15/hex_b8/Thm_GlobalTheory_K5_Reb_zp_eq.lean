-- Prove2me | Theorems.hex_15.hex_b8.Thm_GlobalTheory_K5_Reb_zp_eq
-- name    : GlobalTheory.K5.Reb.zp_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:21:51.413828+00:00
-- url     : https://prove2.me/theorems/15b8fee2-2817-52c4-8927-3a40d1703ce5
-- title:
--   Reb: zp eq
-- statement:
--   The Reb construction uses the zp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricLevelH1Coboundary.lean#L100-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricLevelH1Coboundary.lean#L100-L116

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleTwistedCoboundaryStatement
import Definitions.hex_37.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameterStatement
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1Coboundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Reb
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {T : GlobalTheory.K5.Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω}

theorem GlobalTheory.K5.Reb.zp_eq (hψ : IsReb T L ψ) (z : ℤ_[p]) :
    ψ (algebraMap ℤ_[p] (O0 p) z) = algebraMap (O0 p) Ω (algebraMap ℤ_[p] (O0 p) z) := by sorry
