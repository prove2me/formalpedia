-- Prove2me | Theorems.hex_01.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_ConcNWeight_eJ_coeff_one_re_pos
-- name    : Formalism.L2.GlobalTheoryTheory.ConcNWeight.eJ_coeff_one_re_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:01:44.254566+00:00
-- url     : https://prove2.me/theorems/01845e1c-0a20-5b0c-a025-2a5b20ae79b0
-- title:
--   Conc NWeight: e J coeff one re pos
-- statement:
--   The Conc NWeight construction uses the e J coeff one re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNWeight.lean#L131-L152

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_4a.hex_0a.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropertyWOfEstimates
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_c8.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcNWeight
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.factG
attribute [local instance] Formalism.L2.GlobalTheoryTheory.ConcNWeight.neZeroG

theorem Formalism.L2.GlobalTheoryTheory.ConcNWeight.eJ_coeff_one_re_pos (g N kk s : ℕ) [NeZero g] (ψ₀ : AddChar (ZMod g) ℂ) :
    0 < ((eJ g N kk s ψ₀).coeff 1).re := by sorry
