-- Prove2me | Theorems.hex_43.hex_4e.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_cf_nonneg
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.cf_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:03.121632+00:00
-- url     : https://prove2.me/theorems/434ea527-44ea-553c-925b-6d94782b7dd2
-- title:
--   LWMaj: cf nonneg
-- statement:
--   The LWMaj construction uses the cf nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L97-L98

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z]
variable {S : Set (Z → ℂ)} {B : ℕ → ℝ}

theorem PositivityTheory.Rg.Rsw.L.LWMaj.cf_nonneg (hB : ∀ N, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B N) (j : ℕ) : 0 ≤ cf S j := by sorry
