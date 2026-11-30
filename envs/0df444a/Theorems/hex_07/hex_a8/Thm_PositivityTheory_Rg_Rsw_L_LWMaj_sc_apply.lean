-- Prove2me | Theorems.hex_07.hex_a8.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_sc_apply
-- name    : PositivityTheory.Rg.Rsw.L.LWMaj.sc_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:42:24.542888+00:00
-- url     : https://prove2.me/theorems/07a8e12e-f14c-5bc7-9096-38746ea6777a
-- title:
--   LWMaj: sc apply
-- statement:
--   The LWMaj construction uses the sc apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LWMajA.lean#L16-L16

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
omit [FiniteDimensional ℝ Z]

theorem PositivityTheory.Rg.Rsw.L.LWMaj.sc_apply (j : ℕ) (z : Z) : sc j z = ((2 : ℝ) ^ j)⁻¹ • z := by sorry
