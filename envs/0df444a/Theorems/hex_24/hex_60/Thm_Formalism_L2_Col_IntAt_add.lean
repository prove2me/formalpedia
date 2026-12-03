-- Prove2me | Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
-- name    : Formalism.L2.Col.IntAt.add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:32:36.068696+00:00
-- url     : https://prove2.me/theorems/246057e4-f3c7-584e-9c7f-6b0f56b61e67
-- title:
--   Int At: add
-- statement:
--   The Int At construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdLatUnimodular.lean#L438-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/StdLatUnimodular.lean#L438-L445

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_da.hex_fe.Def_Formalism_HermitianLattices_DualOrthSum
import Definitions.hex_9b.hex_a4.Def_Formalism_HermitianLattices_NeighbourConstruct
import Definitions.hex_c4.hex_72.Def_Formalism_SatakeDualWeyl_StatementB
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Col.IntAt.add {P : HeightOneSpectrum (𝓞 E)} {a b : E} (ha : IntAt P a) (hb : IntAt P b) :
    IntAt P (a + b) := by sorry
