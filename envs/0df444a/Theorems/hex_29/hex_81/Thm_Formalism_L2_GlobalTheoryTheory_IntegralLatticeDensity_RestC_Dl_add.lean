-- Prove2me | Theorems.hex_29.hex_81.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_Dl_add
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.Dl_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:11:42.258143+00:00
-- url     : https://prove2.me/theorems/2981b508-0c78-5efe-9469-845d645e612b
-- title:
--   Rest C: Dl add
-- statement:
--   The Rest C construction uses the Dl add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L84-L88

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7} {N N' : ℕ} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
local notation "Ser" => MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.Dl_add (l : List (Matrix (Fin N') (Fin N) D.host.E)) (F G : Ser) :
    Dl lam l (F + G) = Dl lam l F + Dl lam l G := by sorry
