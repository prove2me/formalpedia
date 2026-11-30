-- Prove2me | Theorems.hex_0a.hex_fe.Thm_Formalism_L2_Col_mti_map_initMinor
-- name    : Formalism.L2.Col.mti_map_initMinor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:23:28.569309+00:00
-- url     : https://prove2.me/theorems/0afef4b7-b526-59c7-a6c9-f0451c4d44ce
-- title:
--   Col: mti map init Minor
-- statement:
--   The Col construction uses the mti map init Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L102-L108

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.mti_map_initMinor {r m q : ℕ} (I : Fin q → Fin r) (hq : q ≤ m) :
    map s (Formalism.GradedWeylDivisibility.initMinor K I hq : MvPolynomial (Fin r × Fin m) K) = Formalism.GradedWeylDivisibility.initMinor K' I hq := by sorry
