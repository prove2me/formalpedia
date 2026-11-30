-- Prove2me | Theorems.hex_0a.hex_cc.Thm_Formalism_L2_Pj_matrixExtendByZero_add
-- name    : Formalism.L2.Pj.matrixExtendByZero_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:53:18.96658+00:00
-- url     : https://prove2.me/theorems/0acc586b-31a0-5583-af09-86e3f82e2558
-- title:
--   Pj: matrix Extend By Zero add
-- statement:
--   The Pj construction uses the matrix Extend By Zero add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PartitionExtendByZeroAntitone.lean#L55-L56

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_4a.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EmbKCoe
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}

theorem Formalism.L2.Pj.matrixExtendByZero_add {p : ℕ} (f g : Fin p → ℕ) (i : ℕ) : ext0 (fun k => f k + g k) i = ext0 f i + ext0 g i := by sorry
