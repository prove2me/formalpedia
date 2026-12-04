-- Prove2me | Theorems.hex_0a.hex_0c.Thm_GlobalTheory_SymLevelMul_entB_eq
-- name    : GlobalTheory.SymLevelMul.entB_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:03:29.071093+00:00
-- url     : https://prove2.me/theorems/0a0c54cc-c5c9-5cb5-a86f-9978fa419a7b
-- title:
--   Sym Level Mul: ent B eq
-- statement:
--   The Sym Level Mul construction uses the ent B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L99-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L99-L107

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
omit [StarRing E]

theorem GlobalTheory.SymLevelMul.entB_eq (hq : q ≠ 0) (k₀ n c : ℕ) (g : HomE E (n + c) (n + c)) (p p' : ℕ) :
    entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) g p p' = co q k₀ n c (g (bvecG E q k₀ n c p')) p := by sorry
