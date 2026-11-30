-- Prove2me | Theorems.hex_05.hex_f6.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_norm_sc
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.norm_sc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:40:07.568729+00:00
-- url     : https://prove2.me/theorems/05f6daa9-400e-417d-af40-d1325cde01af
-- title:
--   LWMaj: norm sc
-- statement:
--   The LWMaj construction uses the norm sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L28-L29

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
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem PositivityTheory.Rg.Rsw.L.LWMaj.norm_sc (j : ℕ) (z : Z) : ‖sc j z‖ = ‖z‖ / 2 ^ j := by sorry
