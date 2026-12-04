-- Prove2me | Theorems.hex_12.hex_90.Thm_Formalism_L2_Col_til_tmv_globLat
-- name    : Formalism.L2.Col.til_tmv_globLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:34.158481+00:00
-- url     : https://prove2.me/theorems/129088d4-0845-5b5a-b9dc-d9080b88fe64
-- title:
--   Col: til tmv glob Lat
-- statement:
--   The Col construction uses the til tmv glob Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L200-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L200-L213

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.til_tmv_globLat {n : ℕ} (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
    Formalism.UG.CS.globLat (padA F E n y) (stdLat E (n + 1)) = tilN (Formalism.UG.CS.globLat y (stdLat E n)) := by sorry
