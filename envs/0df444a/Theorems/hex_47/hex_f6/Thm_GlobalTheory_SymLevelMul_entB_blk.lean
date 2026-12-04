-- Prove2me | Theorems.hex_47.hex_f6.Thm_GlobalTheory_SymLevelMul_entB_blk
-- name    : GlobalTheory.SymLevelMul.entB_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:29:15.418701+00:00
-- url     : https://prove2.me/theorems/47f65c20-22ba-5541-b448-9c5997ac14ce
-- title:
--   Sym Level Mul: ent B blk
-- statement:
--   The Sym Level Mul construction uses the ent B blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L219-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L219-L233

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_17.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.SymLevelMul
open Loc LocE GlobalTheory.SymLevelInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem GlobalTheory.SymLevelMul.entB_blk (hq : q ≠ 0) (hP : (q : 𝓞 E) ∈ P.asIdeal) {k₀ rS r t n c : ℕ} (hk : k₀ ≤ n) (hr : k₀ + rS < r)
    {g : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hg : g ∈ JGsym P q k₀ rS r t n c) (i : ℕ)
    (l l' : ℕ) (hl : l < n + c) (hl' : l' < r + i * t) (h : r + i * t ≤ l) :
    redP P (entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g.toLinearMap l l') = 0 := by sorry
