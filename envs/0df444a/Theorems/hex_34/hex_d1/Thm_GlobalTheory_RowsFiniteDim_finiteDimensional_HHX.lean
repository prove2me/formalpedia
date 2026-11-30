-- Prove2me | Theorems.hex_34.hex_d1.Thm_GlobalTheory_RowsFiniteDim_finiteDimensional_HHX
-- name    : GlobalTheory.RowsFiniteDim.finiteDimensional_HHX
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:55.808696+00:00
-- url     : https://prove2.me/theorems/34d1db43-b38c-52fd-a641-c16e60e46992
-- title:
--   Rows Finite Dim: finite Dimensional HHX
-- statement:
--   The Rows Finite Dim construction uses the finite Dimensional HHX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDimensionalHHX.lean#L10-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDimensionalHHX.lean#L10-L18

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_94.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfLowest
import Definitions.hex_b0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhLocOfIntegrablePh
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalHHX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.RowsFiniteDim

theorem GlobalTheory.RowsFiniteDim.finiteDimensional_HHX : Formalism.L2.SG.RowsDef.RowsFinDim → ∀ (D : D7) (X : HidaSetting D),
    Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) → FiniteDimensional ℂ (HHX X) := by sorry
