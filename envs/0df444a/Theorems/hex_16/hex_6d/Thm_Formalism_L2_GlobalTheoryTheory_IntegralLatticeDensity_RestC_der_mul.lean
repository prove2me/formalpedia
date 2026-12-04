-- Prove2me | Theorems.hex_16.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_mul
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:10:59.865156+00:00
-- url     : https://prove2.me/theorems/166dccd6-c1bd-5f88-a659-055d6542837f
-- title:
--   Rest C: der mul
-- statement:
--   The Rest C construction uses the der mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L57-L62

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Theorems.hex_65.hex_b0.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_mul
import Theorems.hex_ea.hex_b8.Thm_Formalism_L2_Th1_A_der_mul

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_mul (y : Matrix (Fin N') (Fin N) D.host.E) (F G : Ser) :
    der D lam y (F * G) = F * der D lam y G + G * der D lam y F := by sorry
