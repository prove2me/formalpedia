-- Prove2me | Theorems.hex_17.hex_02.Thm_GlobalTheory_DatumLaw_entB_comp
-- name    : GlobalTheory.DatumLaw.entB_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:22:06.527196+00:00
-- url     : https://prove2.me/theorems/1702baef-a92f-578a-82a3-9ba8eac2c84f
-- title:
--   Datum Law: ent B comp
-- statement:
--   The Datum Law construction uses the ent B comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L416-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L416-L445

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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
omit [StarRing E]

theorem GlobalTheory.DatumLaw.entB_comp {N'' N k₀ c'' n'' c' n' c n : ℕ} (hk : k₀ ≤ n') (ex'' ex' ex : ℕ → ℕ) (x : HomE E (n' + c') N)
    (y : HomE E N'' (n' + c')) :
    IsMul (n' + c') (entB (qOf P) k₀ c' n' c n ex' ex x) (entB (qOf P) k₀ c'' n'' c' n' ex'' ex' y)
      (entB (qOf P) k₀ c'' n'' c n ex'' ex (x ∘ₗ y)) := by sorry
