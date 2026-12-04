-- Prove2me | Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
-- name    : GlobalTheory.DatumLaw.IsMul.div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:22:07.657239+00:00
-- url     : https://prove2.me/theorems/2cd42566-6ba7-5940-8626-27c8357c46d6
-- title:
--   Is Mul: div
-- statement:
--   The Is Mul construction uses the div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L260-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L260-L270

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {a b n : ℕ} {A B C : ℕ → ℕ → E}

theorem GlobalTheory.DatumLaw.IsMul.div (h : IsMul n A B C) (hA : IntM P b n A) (hB : IntM P n a B) {p p' : ℕ} (hp : p < b) (hp' : p' < a)
    (hd : ∀ l, l < n → IntAt P (A p l / (qOf P : E)) ∨ IntAt P (B l p' / (qOf P : E))) :
    IntAt P (C p p' / (qOf P : E)) := by sorry
