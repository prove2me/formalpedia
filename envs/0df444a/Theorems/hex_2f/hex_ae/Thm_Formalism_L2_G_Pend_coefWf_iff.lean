-- Prove2me | Theorems.hex_2f.hex_ae.Thm_Formalism_L2_G_Pend_coefWf_iff
-- name    : Formalism.L2.G.Pend.coefWf_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:22:49.987897+00:00
-- url     : https://prove2.me/theorems/2fae0bfb-ae6a-5da4-a735-72ff1c17ae7e
-- title:
--   Pend: coef Wf iff
-- statement:
--   The Pend construction uses the coef Wf iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L161-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L161-L169

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}

theorem Formalism.L2.G.Pend.coefWf_iff {σ : Type*} (F : MvPowerSeries σ ℂ_[p]) :
    CoefWf F ↔ ∃ b : MvPowerSeries σ (K0 p), map (k0ToC p) b = F := by sorry
