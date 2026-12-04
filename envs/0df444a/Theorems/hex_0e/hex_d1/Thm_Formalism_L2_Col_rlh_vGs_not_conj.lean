-- Prove2me | Theorems.hex_0e.hex_d1.Thm_Formalism_L2_Col_rlh_vGs_not_conj
-- name    : Formalism.L2.Col.rlh_vGs_not_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:19:30.637154+00:00
-- url     : https://prove2.me/theorems/0ed1d447-6396-5b15-a7c3-c3dd3ff2fc88
-- title:
--   Col: rlh v Gs not conj
-- statement:
--   The Col construction uses the rlh v Gs not conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelHost.lean#L94-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelHost.lean#L94-L120

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.rlh_vGs_not_conj (hPr : Pr.Ok) {w w' : Pl X.E} (hw : w ∈ Pr.vGs) (hw' : w' ∈ Pr.vGs) : w' ≠ conjPrime₂ w := by sorry
