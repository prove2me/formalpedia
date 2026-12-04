-- Prove2me | Theorems.hex_3b.hex_d5.Thm_GlobalTheory_SymLevelInv_mat_mul_inv
-- name    : GlobalTheory.SymLevelInv.mat_mul_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:24:42.56001+00:00
-- url     : https://prove2.me/theorems/3bd51e83-c1d0-591a-b1f2-e206e54e6fa1
-- title:
--   Sym Level Inv: mat mul inv
-- statement:
--   The Sym Level Inv construction uses the mat mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L176-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L176-L189

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.SymLevelInv
open Loc LocE
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [NumberField E] [StarRing E]

theorem GlobalTheory.SymLevelInv.mat_mul_inv {N : ℕ} (g : Sp E N ≃ₗ[E] Sp E N) {p p' : ℕ} (hp : p < N) :
    ∑ l ∈ Finset.range N, mat g p l * mat (g⁻¹ : Sp E N ≃ₗ[E] Sp E N) l p' = if p = p' then 1 else 0 := by sorry
