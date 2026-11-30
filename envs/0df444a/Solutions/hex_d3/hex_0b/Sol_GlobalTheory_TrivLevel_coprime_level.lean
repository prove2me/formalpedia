-- Prove2me | solution 1 for GlobalTheory.TrivLevel.coprime_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:44:39.381175+00:00
-- url     : https://prove2.me/submissions/b16be967-13d1-4a44-b6c1-0b263c3ea5b6

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_98.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LevelDvdBadN
import Theorems.hex_c6.hex_1a.Thm_GlobalTheory_TrivLevel_level_dvd_badN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrivLevel
namespace GlobalTheory.TrivLevel
theorem _root_.solution {D : D7} (T : Full D) (hF : LawsFull T) (j : ℕ) (hj : InR D j) (n : ℕ) {k : ℕ}
    (hk : Nat.Coprime k (badN D)) : Nat.Coprime k (T.dδ j n).l₂.M := by
  have hM : (T.dδ j n).l₂.M = T.Q.l.M * (T.dδ j n).pd := (hF.sh.dLev j hj n).2.1
  have hl : T.Q.l.M = D.host.g 0 * D.host.g 1 := hF.p.toLawsCore.pins.2.1.1
  have hc : ∀ p ∈ D.host.levelPrimes, Nat.Coprime k p := fun p hp =>
    Nat.Coprime.coprime_dvd_right (level_dvd_badN D hp) hk
  obtain ⟨p, hp, hpd⟩ := hF.sh.dPd
  have hpl : p ∈ D.host.levelPrimes := by
    rcases hp with rfl | rfl
    exacts [D.host.pde_level.1, D.host.pde_level.2]
  rw [hM, hl, hpd j hj n]
  exact ((hc _ (D.host.g_level 0)).mul_right (hc _ (D.host.g_level 1))).mul_right (hc p hpl)
end GlobalTheory.TrivLevel
