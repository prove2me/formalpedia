-- Prove2me | Theorems.hex_11.hex_9b.Thm_Formalism_L2_PairingIndexBounds_Eq_norm_one_unit_ideal
-- name    : Formalism.L2.PairingIndexBounds.Eq.norm_one_unit_ideal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:28:14.531444+00:00
-- url     : https://prove2.me/theorems/119b1d8b-ee16-59e7-8c2a-fd53774ba0e5
-- title:
--   Eq: norm one unit ideal
-- statement:
--   The Eq construction uses the norm one unit ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/NormOneUnitIdeal.lean#L36-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/NormOneUnitIdeal.lean#L36-L98

import Definitions.hex_3b.hex_32.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_ReductionOf
import Definitions.hex_3a.hex_06.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Matrix
variable (D : D7)

theorem Formalism.L2.PairingIndexBounds.Eq.norm_one_unit_ideal : NormOneUnitIdeal D := by sorry
