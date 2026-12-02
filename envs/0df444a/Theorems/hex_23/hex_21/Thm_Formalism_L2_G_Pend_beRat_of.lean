-- Prove2me | Theorems.hex_23.hex_21.Thm_Formalism_L2_G_Pend_beRat_of
-- name    : Formalism.L2.G.Pend.beRat_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:08:36.660864+00:00
-- url     : https://prove2.me/theorems/2321a725-a252-594b-a779-df557da757cf
-- title:
--   Pend: be Rat of
-- statement:
--   The Pend construction uses the be Rat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L181-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L181-L211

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

theorem Formalism.L2.G.Pend.beRat_of (g : G1 p) (hex : PowerSeries.constantCoeff g.ex = 0)
    (hB : CoefWf (g.be (X 0) (X 1) : MvPowerSeries (Fin 2) ℂ_[p]))
    (hE : CoefWf (g.ex : MvPowerSeries Unit ℂ_[p])) (e : K0 p) : BeRat g (k0ToC p e) := by sorry
