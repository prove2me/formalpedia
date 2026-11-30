-- Prove2me | Theorems.hex_0c.hex_80.Thm_P2M_GlobalTheory_NonDegSquare_sb_zero__9b3a7b7ab321
-- name    : P2M_GlobalTheory_NonDegSquare_sb_zero__9b3a7b7ab321
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:22:40.21183+00:00
-- url     : https://prove2.me/theorems/0c80fe2b-3a05-5e0d-8a18-8fecaf306ffd
-- title:
--   P2 M Global Theory Non Deg Square sb zero  9b3a7b7ab321: P2 M Global Theory Non Deg Square sb zero  9b3a7b7ab321
-- statement:
--   The P2 M Global Theory Non Deg Square sb zero  9b3a7b7ab321 construction uses the P2 M Global Theory Non Deg Square sb zero  9b3a7b7ab321 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L54-L55

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] {σ τ : Type} {dd : ℕ}

theorem P2M_GlobalTheory_NonDegSquare_sb_zero__9b3a7b7ab321 {n : ℕ} {a : Fin n → Fin dd → MvPowerSeries τ C} (ha : ∀ j, Zc (a j)) :
    (fun i => sb a ((0 : Pt C n dd) i)) = 0 := by sorry

alias «GlobalTheory».«NonDegSquare».«sb_zero'» := P2M_GlobalTheory_NonDegSquare_sb_zero__9b3a7b7ab321
