-- Prove2me | Theorems.hex_1c.hex_ca.Thm_Formalism_L2_Col_GSD_Ev_span_ev_le_range_lin
-- name    : Formalism.L2.Col.GSD.Ev.span_ev_le_range_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:45:26.064483+00:00
-- url     : https://prove2.me/theorems/1cca91b5-e318-518d-9a5c-ed39fa3d2817
-- title:
--   Ev: span ev le range lin
-- statement:
--   The Ev construction uses the span ev le range lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L36-L39

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
open Formalism.L2.Col.GSD Formalism.L2.Col.GSD.Ev
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} {σ : K →+* ℂ} (E : S.Ev σ)

theorem Formalism.L2.Col.GSD.Ev.span_ev_le_range_lin : Submodule.span ℂ (Set.range E.ev) ≤ LinearMap.range E.lin := by sorry
