-- Prove2me | Theorems.hex_0e.hex_fc.Thm_Formalism_L2_Th1_F2_not_all_killed
-- name    : Formalism.L2.Th1.F2.not_all_killed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:44:40.270417+00:00
-- url     : https://prove2.me/theorems/0efc329d-fc71-547c-9d74-75ede3b90f57
-- title:
--   F2: not all killed
-- statement:
--   The F2 construction uses the not all killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/TwoTorsionOffKernelsExists.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/TwoTorsionOffKernelsExists.lean#L26-L39

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity

theorem Formalism.L2.Th1.F2.not_all_killed (L : PeriodPair) (c : ℂ) (hc : c.re = 1 / 2) : ∃ x ∈ L.lattice, c * (x / 2) ∉ L.lattice := by sorry
