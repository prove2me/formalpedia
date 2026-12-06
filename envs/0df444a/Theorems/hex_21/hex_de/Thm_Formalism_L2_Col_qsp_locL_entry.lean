-- Prove2me | Theorems.hex_21.hex_de.Thm_Formalism_L2_Col_qsp_locL_entry
-- name    : Formalism.L2.Col.qsp_locL_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:35:00.511257+00:00
-- url     : https://prove2.me/theorems/21de21e7-a20e-5bc5-85b2-7a9e70854ee7
-- title:
--   Col: qsp loc L entry
-- statement:
--   The Col construction uses the qsp loc L entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQBOpen.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQBOpen.lean#L70-L81

import Definitions.hex_ce.hex_f7.Def_Formalism_LocalToGlobal_Columns_TwQBridge
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
import Definitions.hex_16.hex_9e.Def_Formalism_LocalToGlobal_Columns_TwQBOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.L2.Col.qsp_locL_entry {z : Fin n → E ⊗[F] v.adicCompletion F} (hz : z ∈ Formalism.L2.Herm.locL v (stdLat E n)) (i : Fin n) :
    z i ∈ Formalism.BasicNotions.intV E v := by sorry
