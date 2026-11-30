-- Prove2me | Theorems.hex_3a.hex_ed.Thm_Formalism_MainNotions_product_zeroth_first_parts_kvalGe_anti
-- name    : Formalism.MainNotions.product_zeroth_first_parts.kvalGe_anti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:08:13.364919+00:00
-- url     : https://prove2.me/theorems/3aedb25e-9d97-5759-817a-f8819fa0af72
-- title:
--   product zeroth first parts: kval Ge anti
-- statement:
--   The product zeroth first parts construction uses the kval Ge anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LogbAddOneNonneg.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/JetPolynomialLogs/LogbAddOneNonneg.lean#L7-L12

import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts

theorem Formalism.MainNotions.product_zeroth_first_parts.kvalGe_anti {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 l : ℕ) [Fact l.Prime] (nu : Lt → YoungDiagram)
    (Th : MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) {B B' : ℝ} (hB : B' ≤ B) (h : KvalGe N0 N1 l nu Th B) :
    KvalGe N0 N1 l nu Th B' := by sorry
