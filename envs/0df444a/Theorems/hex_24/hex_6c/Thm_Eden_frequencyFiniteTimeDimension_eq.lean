-- Prove2me | Theorems.hex_24.hex_6c.Thm_Eden_frequencyFiniteTimeDimension_eq
-- name    : Eden.frequencyFiniteTimeDimension_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:20:52.763331+00:00
-- url     : https://prove2.me/theorems/246cf38f-1dbc-5288-b1d1-41571feabde1
-- title:
--   Eden: frequency Finite Time Dimension eq
-- statement:
--   The Eden construction uses the frequency Finite Time Dimension eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyDimensions.lean#L26-L29
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/FrequencyDimensions.lean#L26-L29

import Definitions.hex_26.hex_bd.Def_Eden_FrequencySingularValues
import Definitions.hex_42.hex_5b.Def_Eden_DimensionConvergence
import Definitions.hex_a7.hex_e9.Def_Eden_FrequencyDimensions
set_option autoImplicit true
noncomputable section
open Set Filter Topology
open Eden

theorem Eden.frequencyFiniteTimeDimension_eq (c ν : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (p : PhaseSpace) : frequencyFiniteTimeDimension c ν t p = finiteTimeDimension c t p := by sorry
