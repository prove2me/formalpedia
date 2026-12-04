-- Prove2me | solution 1 for Formalism.L2.SG.ResidEvFree.not_dvd_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:24:57.418155+00:00
-- url     : https://prove2.me/submissions/43d89cef-d734-4102-8cd3-f3c6b2a8eec5

import Definitions.hex_6b.hex_1f.Def_Formalism_SharpRestriction_SmoothDesignExistence_ClosedLinkSOfClosedPeriodAndFiltration
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ResidEvFree
open Formalism.MainNotions.ShortIntervalPrimes Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open NumberField Ideal
namespace Formalism.L2.SG.ResidEvFree
theorem _root_.solution {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (h : p % N = 1 % N) : ¬ p ∣ N := by
  intro hd
  have hle : p ≤ N := Nat.le_of_dvd hN hd
  rcases Nat.lt_or_ge N 2 with h2 | h2
  · have := hp.two_le
    omega
  · have h1 : 1 % N = 1 := Nat.mod_eq_of_lt h2
    rcases Nat.lt_or_ge p N with hl | hl
    · rw [Nat.mod_eq_of_lt hl, h1] at h
      exact hp.one_lt.ne' h
    · have hpN : p = N := le_antisymm hle hl
      rw [hpN, Nat.mod_self, h1] at h
      exact absurd h (by norm_num)
end Formalism.L2.SG.ResidEvFree
