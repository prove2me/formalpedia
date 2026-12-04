-- Prove2me | Theorems.hex_40.hex_c0.Thm_GlobalTheory_SymLevelInv_mat_blk
-- name    : GlobalTheory.SymLevelInv.mat_blk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:48:40.895362+00:00
-- url     : https://prove2.me/theorems/40c093c6-c339-5d6b-9efa-a6f76e618b36
-- title:
--   Sym Level Inv: mat blk
-- statement:
--   The Sym Level Inv construction uses the mat blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L239-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L239-L268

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
variable {P q}

theorem GlobalTheory.SymLevelInv.mat_blk (hq : q ≠ 0) (hP : (q : 𝓞 E) ∈ P.asIdeal) {k₀ rS r t n : ℕ} (hr : k₀ + rS < r)
    {g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)} (hg : g ∈ JGsym P q k₀ rS r t n 0) (i : ℕ)
    (l l' : ℕ) (hl : l < n) (hl' : l' < r + i * t) (h : r + i * t ≤ l) :
    redP P (mat g l l') = 0 := by sorry
