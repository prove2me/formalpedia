-- Prove2me | Theorems.hex_46.hex_72.Thm_UpperTheory_Kd_L_wcoc
-- name    : UpperTheory.Kd.L.wcoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:31:50.441483+00:00
-- url     : https://prove2.me/theorems/46721f7b-b483-5cd7-aed5-b5ebe4844a75
-- title:
--   L: wcoc
-- statement:
--   The L construction uses the wcoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/WcocEdge0.lean#L130-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/WcocEdge0.lean#L130-L149

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_f8.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_ConstInt
import Definitions.hex_d2.hex_27.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_WcocEdge0
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L
attribute [local instance] algMdl

theorem UpperTheory.Kd.L.wcoc :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [CharZero Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (N : ℕ) [NeZero N] (c d : ℕ) (gm : (ZMod l)ˣ → SL(2, ℤ)), Par l N c d gm → ∀ (x : ZMod N) (m n : ℕ), 1 ≤ m → (∀ σ, wkMu X l n m N x c d σ ∈ topL X (topMu l n m N) ∧ wkMu X l n m N x c d σ ≠ 0) ∧ ∀ σ ∈ fixMu Ω (topMu l n m N), ∀ τ ∈ fixMu Ω (topMu l n m N), ∃ u ∈ topL X (topMu l n m N), u ≠ 0 ∧ wkMu X l n m N x c d (σ * τ) = wkMu X l n m N x c d σ * X.gal σ (wkMu X l n m N x c d τ) * u ^ l ^ n := by sorry
