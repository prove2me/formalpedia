-- Prove2me | Theorems.hex_24.hex_1f.Thm_GlobalTheory_NonDegSquare_kill_dfc_gp
-- name    : GlobalTheory.NonDegSquare.kill_dfc_gp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:58:29.48845+00:00
-- url     : https://prove2.me/theorems/241f7fc7-9144-51cb-a183-a00d9ffbe329
-- title:
--   Non Deg Square: kill dfc gp
-- statement:
--   The Non Deg Square construction uses the kill dfc gp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L208-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateFormalBiextensionSquare.lean#L208-L221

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

theorem GlobalTheory.NonDegSquare.kill_dfc_gp (c col k : Fin 2) :
    killCompl (emb dd ![c, col, col]) (dfc Y (colOf (gp C (Fin 2 × Fin dd) (0 : Fin 3)) k)
      (colOf (gp C (Fin 2 × Fin dd) 1) k) (colOf (gp C (Fin 2 × Fin dd) 2) k)) =
      if col = k ∧ c = col then dfc Y (pt C dd (0 : Fin 3)) (pt C dd 1) (pt C dd 2) else 0 := by sorry
