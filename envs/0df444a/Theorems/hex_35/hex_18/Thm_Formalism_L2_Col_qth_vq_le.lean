-- Prove2me | Theorems.hex_35.hex_18.Thm_Formalism_L2_Col_qth_vq_le
-- name    : Formalism.L2.Col.qth_vq_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:46:35.278011+00:00
-- url     : https://prove2.me/theorems/3518ffe6-b52b-5b12-af81-19f768994045
-- title:
--   Col: qth vq le
-- statement:
--   The Col construction uses the qth vq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthCloseScl.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/QthCloseScl.lean#L15-L17

import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_39.hex_19.Def_Formalism_LocalToGlobal_Columns_QthCloseScl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq0 : (q : E) ≠ 0)

theorem Formalism.L2.Col.qth_vq_le : P.valuation E (q : E) ≤ 1 := by sorry
