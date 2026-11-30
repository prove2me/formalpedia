-- Prove2me | Theorems.hex_2f.hex_4b.Thm_GlobalTheory_Glue_SiegLoc_coef
-- name    : GlobalTheory.Glue.SiegLoc.coef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T17:15:19.250241+00:00
-- url     : https://prove2.me/theorems/2f4b8a79-3e07-5ceb-b272-56e2de32f531
-- title:
--   Sieg Loc: coef
-- statement:
--   The Sieg Loc construction uses the coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LogCoordsUnitValueTwoVariableIntegralExpansion.lean#L41-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LogCoordsUnitValueTwoVariableIntegralExpansion.lean#L41-L99

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
import Definitions.hex_e6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDlogCoef
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelEmbeddingInjectiveRangeAdjoinRootsStatement
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Definitions.hex_b4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesAndDerivUniqueOfCoefficientsStatement
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnitStatement
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpOfPow
import Definitions.hex_c2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LogCoordsUnitValueTwoVariableIntegralExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.Glue GlobalTheory.Glue.SiegLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
open Polynomial GlobalTheory.K5.DlogCoef GlobalTheory.K5.DlogUniq

theorem GlobalTheory.Glue.SiegLoc.coef {N M : ℕ} (m : ℕ) (a : Fin N → Fin M → O0 p) (w α β : On p (m + 1))
    (hsum : w = ∑ i : Fin N, ∑ j : Fin M,
      algebraMap (O0 p) (On p (m + 1)) (a i j) * xn p (m + 1) ^ (i : ℕ) * yn p (m + 1) ^ (j : ℕ))
    (h : IsDlog p (m + 1) w α β) :
    w * α - ∑ i : Fin N, ∑ j : Fin M, ((j : ℕ) : On p (m + 1)) * algebraMap (O0 p) (On p (m + 1)) (a i j) *
        xn p (m + 1) ^ (i : ℕ) * yn p (m + 1) ^ (j : ℕ) ∈ Ideal.span {(p : On p (m + 1)) ^ (m + 1)} ∧
    (w * β - ∑ i : Fin N, ∑ j : Fin M, ((i : ℕ) : On p (m + 1)) * algebraMap (O0 p) (On p (m + 1)) (a i j) *
        xn p (m + 1) ^ (i : ℕ) * yn p (m + 1) ^ (j : ℕ)) * (xn p (m + 1) ^ (p ^ m) - 1) ∈
      Ideal.span {(p : On p (m + 1)) ^ (m + 1)} := by sorry
