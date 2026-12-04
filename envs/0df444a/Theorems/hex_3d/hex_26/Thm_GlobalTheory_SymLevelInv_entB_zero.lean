-- Prove2me | Theorems.hex_3d.hex_26.Thm_GlobalTheory_SymLevelInv_entB_zero
-- name    : GlobalTheory.SymLevelInv.entB_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:17:35.647594+00:00
-- url     : https://prove2.me/theorems/3d269449-ae6c-5906-b2ef-393a370d361f
-- title:
--   Sym Level Inv: ent B zero
-- statement:
--   The Sym Level Inv construction uses the ent B zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaCharSymMulInvEqOne.lean#L169-L173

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

theorem GlobalTheory.SymLevelInv.entB_zero (k₀ n : ℕ) (ex : ℕ → ℕ) (g : HomE E (n + 0) (n + 0)) {p p' : ℕ} (hp : p < n) (hp' : p' < n) :
    entB q k₀ 0 n 0 n ex ex g p p' = mat g p p' := by sorry
