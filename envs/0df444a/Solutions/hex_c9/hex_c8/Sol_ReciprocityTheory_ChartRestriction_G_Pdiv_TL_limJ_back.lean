-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_back
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:25:51.344929+00:00
-- url     : https://prove2.me/submissions/5d6e782a-0327-4056-a410-297c8de95458

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {O : Type} [CommRing O] (p : ℕ) [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.TL
theorem _root_.solution (x : ∀ n, O ⧸ Ideal.span {(p : O) ^ (n + 1)})
    (hx : ∀ n, redQ p n (x (n + 1)) = x n) (m : ℕ) :
    ∀ j (a : O), Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + j + 1)}) a = x (m + j) →
      Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + 1)}) a = x m := by
  intro j
  induction j with
  | zero =>
    intro a ha
    simpa using ha
  | succ j ih =>
    intro a ha
    apply ih
    have ha' : Ideal.Quotient.mk (Ideal.span {(p : O) ^ (m + j + 1 + 1)}) a = x (m + j + 1) := ha
    rw [← hx (m + j), ← ha']
    first
    | rfl
    | simp [redQ]
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
