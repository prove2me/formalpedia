-- Prove2me | Theorems.hex_10.hex_e9.Thm_Formalism_L2_Col_principal_le_congruence_subgroup
-- name    : Formalism.L2.Col.principal_le_congruence_subgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:36:19.529958+00:00
-- url     : https://prove2.me/theorems/10e9915f-18b0-501a-b170-09ac824380e3
-- title:
--   Col: principal le congruence subgroup
-- statement:
--   The Col construction uses the principal le congruence subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Adelic.lean#L160-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Adelic.lean#L160-L164

import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic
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
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ)
variable [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.principal_le_congruence_subgroup : K1 hc n ST SG ≤ J0 hc n ST := by sorry
