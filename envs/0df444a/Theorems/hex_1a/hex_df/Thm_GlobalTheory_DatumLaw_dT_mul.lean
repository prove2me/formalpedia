-- Prove2me | Theorems.hex_1a.hex_df.Thm_GlobalTheory_DatumLaw_dT_mul
-- name    : GlobalTheory.DatumLaw.dT_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:21:11.029282+00:00
-- url     : https://prove2.me/theorems/1adfd20a-c9ce-56be-b747-24c8fec90150
-- title:
--   Datum Law: d T mul
-- statement:
--   The Datum Law construction uses the d T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiMapsAndOmegaLaw.lean#L51-L58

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
variable {κ : Type} [CommRing κ]

theorem GlobalTheory.DatumLaw.dT_mul {n t : ℕ} (hn : t ≤ n) {A B C : ℕ → ℕ → κ}
    (hB : ∀ u l, u < t → t ≤ l → l < n → B l u = 0)
    (hC : ∀ u u', u < t → u' < t → C u u' = ∑ l ∈ Finset.range n, A u l * B l u') :
    dT C t = dT A t * dT B t := by sorry
