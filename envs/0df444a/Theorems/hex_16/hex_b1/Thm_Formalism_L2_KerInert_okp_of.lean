-- Prove2me | Theorems.hex_16.hex_b1.Thm_Formalism_L2_KerInert_okp_of
-- name    : Formalism.L2.KerInert.okp_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:27:14.72842+00:00
-- url     : https://prove2.me/theorems/16b15311-6a68-5af5-8953-f765ad41eff3
-- title:
--   Ker Inert: okp of
-- statement:
--   The Ker Inert construction uses the okp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/BeProp.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/BeProp.lean#L78-L81

import Definitions.hex_e8.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBe
import Definitions.hex_28.hex_36.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSv
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_89.hex_97.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeProp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open MvPowerSeries Formalism.MainNotions.GL3Theta Formalism.L2.G.Pend Formalism.MainNotions.J
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.KerInert.okp_of (D : Formalism.BasicNotions.D7) (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]) (h2 : p ≠ 2) (hin : InertK D p) {α : WW p}
    (hα : (Formalism.MainNotions.FormalGroupSystem.sigW p)^[2] α = α) : (wToC p α, wToC p (Formalism.MainNotions.FormalGroupSystem.sigW p α)) ∈ OKp D lam := by sorry
