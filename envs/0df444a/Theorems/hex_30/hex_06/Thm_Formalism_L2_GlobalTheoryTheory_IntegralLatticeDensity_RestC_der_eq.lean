-- Prove2me | Theorems.hex_30.hex_06.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_der_eq
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T18:03:19.586082+00:00
-- url     : https://prove2.me/theorems/3006ebd9-4333-519c-9c93-729d0bdcbc2b
-- title:
--   Rest C: der eq
-- statement:
--   The Rest C construction uses the der eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/DlAppendSingle.lean#L45-L48

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_0b.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DlAppendSingle
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.der_eq (y : Matrix (Fin N') (Fin N) D.host.E) (F : Ser) :
    der D lam y F = ∑ k : D.what₂.Tau × Fin N' × Fin N,
      algebraMap ℂ_[p] Ser (lamC lam (embT D k.1 (y k.2.1 k.2.2))) * MvPowerSeries.pderiv ℂ_[p] k F := by sorry
