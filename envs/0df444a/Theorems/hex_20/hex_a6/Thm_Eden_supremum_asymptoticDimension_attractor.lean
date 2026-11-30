-- Prove2me | Theorems.hex_20.hex_a6.Thm_Eden_supremum_asymptoticDimension_attractor
-- name    : Eden.supremum_asymptoticDimension_attractor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:54:46.571955+00:00
-- url     : https://prove2.me/theorems/20a606fe-49b4-5f6f-afc6-a88c4e43f91f
-- title:
--   Eden: supremum asymptotic Dimension attractor
-- statement:
--   The Eden construction uses the supremum asymptotic Dimension attractor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/DimensionTable.lean#L145-L147
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/DimensionTable.lean#L145-L147

import Definitions.hex_3a.hex_bc.Def_Eden_SpectrumTable
import Definitions.hex_ec.hex_e9.Def_Eden_FiniteTimeDimension
import Definitions.hex_60.hex_65.Def_Eden_DimensionTable
set_option autoImplicit true
noncomputable section
open Eden

theorem Eden.supremum_asymptoticDimension_attractor {c : ℝ} (hc : 4 < c) :
    sSup (asymptoticDimension c '' attractor) = targetDimension c := by sorry
