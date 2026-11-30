-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.rowOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:57:45.912152+00:00
-- url     : https://prove2.me/submissions/41f5a5a8-f378-4d13-9c46-fcfce48735ee

import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_9e.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffSinglePointZero
import Theorems.hex_ab.hex_33.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
variable {n : ℕ}
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (b : Fin n) (F G : MvPowerSeries (WVO I) C) : rowOf b (F * G) = rowOf b F * rowOf b G := by
  unfold rowOf
  exact VP.subst_mul (fun _ => MvPowerSeries.constantCoeff_X _) F G
end Formalism.L2.FormalSeriesBounds.VP
