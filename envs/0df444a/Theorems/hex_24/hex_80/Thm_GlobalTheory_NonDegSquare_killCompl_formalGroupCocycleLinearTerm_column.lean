-- Prove2me | Theorems.hex_24.hex_80.Thm_GlobalTheory_NonDegSquare_killCompl_formalGroupCocycleLinearTerm_column
-- name    : GlobalTheory.NonDegSquare.killCompl_formalGroupCocycleLinearTerm_column
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:25.499129+00:00
-- url     : https://prove2.me/theorems/24800c2d-81c4-5b72-845d-8744036d956c
-- title:
--   Non Deg Square: kill Compl formal Group Cocycle Linear Term column
-- statement:
--   The Non Deg Square construction uses the kill Compl formal Group Cocycle Linear Term column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L223-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L223-L253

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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {σ τ : Type}
variable {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)

theorem GlobalTheory.NonDegSquare.killCompl_formalGroupCocycleLinearTerm_column (col : Fin 2) (u : Fin 2 × Fin dd → C) :
    killCompl (emb dd fun _ => col) (c2 (Y.rawSelf p) u) = Y.chartLinearTerm fun i => u (col, i) := by sorry
