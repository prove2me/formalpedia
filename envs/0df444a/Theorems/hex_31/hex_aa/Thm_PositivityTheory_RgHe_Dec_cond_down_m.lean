-- Prove2me | Theorems.hex_31.hex_aa.Thm_PositivityTheory_RgHe_Dec_cond_down_m
-- name    : PositivityTheory.RgHe.Dec.cond_down_m
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T14:34:34.538152+00:00
-- url     : https://prove2.me/theorems/31aa5b6c-3089-54a2-a5b3-6c07a15d9b6a
-- title:
--   Dec: cond down m
-- statement:
--   The Dec construction uses the cond down m property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/OccurrenceOfWalk.lean#L146-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/FlipDecomposition/OccurrenceOfWalk.lean#L146-L169

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
variable {lam : Fin (n + 1) → ℝ} {mu : Fin n → ℝ} (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hm : Formalism.QuantumDeterminants.IsHCParam mu)
  {b : Fin (n + 1) ⊕ Fin n → ℕ} (hb : Mono lam mu b) {x : Fin (n + 1) ⊕ Fin n} (hx : 0 < b x)
  (hmin : ∀ y, 0 < b y → Sum.elim lam mu x ≤ Sum.elim lam mu y)
include hl hm hb hx hmin

theorem PositivityTheory.RgHe.Dec.cond_down_m (j : Fin n) (hs : x = Sum.inr j) (s : Fin (n + 1)) : shM mu b j - 1 / 2 ≠ shL lam b s := by sorry
