-- Prove2me | Theorems.hex_39.hex_a0.Thm_Formalism_MainNotions_WachCoordinates_Br_relay_N
-- name    : Formalism.MainNotions.WachCoordinates.Br.relay_N
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:33.412395+00:00
-- url     : https://prove2.me/theorems/39a061c4-9886-59e9-ae29-5d3deaae6d2d
-- title:
--   Br: relay N
-- statement:
--   The Br construction uses the relay N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L76-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PhiItSmul.lean#L76-L105

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_29.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_PhiItSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {O : Type} [CommRing O] {Bs : Formalism.ExponentWindows.E.Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Formalism.ExponentWindows.E.Lat Bs n V)

theorem Formalism.MainNotions.WachCoordinates.Br.relay_N (hh : ℕ) (h5 : ∀ i, L.P5M i hh) (c c' : ZMod n) (k j : ℕ)
    (hc : c' + (k : ZMod n) = c) (Λ : PowerSeries O) (hΛ : Λ ∈ PsM Bs) (a : PowerSeries O) (w τ : V)
    (hw : w ∈ Formalism.ExponentWindows.E.dv Λ (L.pull c' k)) (hτ : τ ∈ L.pull c j) :
    ∃ Pr ∈ PsM Bs, Pr • (a • L.phiIt c j w - τ) ∈ L.N (c + (j : ZMod n)) := by sorry
