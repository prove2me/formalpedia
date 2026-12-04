-- Prove2me | Theorems.hex_2a.hex_10.Thm_GlobalTheory_SymLevelMul_fPos_fIdx
-- name    : GlobalTheory.SymLevelMul.fPos_fIdx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:05:11.065416+00:00
-- url     : https://prove2.me/theorems/2a10c911-54b8-5beb-8a55-9657de58e5a3
-- title:
--   Sym Level Mul: f Pos f Idx
-- statement:
--   The Sym Level Mul construction uses the f Pos f Idx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowTypeMulOnSymmetricLevelAtTypePrime.lean#L66-L69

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
variable {κ : Type} [CommRing κ]

theorem GlobalTheory.SymLevelMul.fPos_fIdx {k₀ c n p : ℕ} (hk : k₀ ≤ n) (hp : p < n + c) :
    fIdx k₀ c n p < n + c ∧ fPos k₀ c n (fIdx k₀ c n p) = p := by sorry
