-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.valuation_eq_pair_of_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:02:17.08505+00:00
-- url     : https://prove2.me/submissions/6898f7ef-706f-4015-be45-5adbc6f5503f

import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValL
import Definitions.hex_0d.hex_fc.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValU
import Theorems.hex_9f.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_unit_of
import Theorems.hex_41.hex_03.Thm_Formalism_L2_FormalSeriesBounds_germLift_of
import Theorems.hex_74.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_unit_germ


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (H : ∀ o, (Y.raw (p o)).Hyps V)
    (Ls : LetSys C dd) (n : ℕ) (hP : ProjPullSt Y p) (hT : ∀ o, RawChart.TCoordSt (H o).cartH)
    (h1 : BiaddSt Y p) (h2 : CrossSt Y p) (h3 : PairSt Y p) : ValEqPSt Y p H Ls n :=
  valuation_eq_pair_of_unit_germ Y p H Ls n (unit_of Y p hP h1 h2 h3) (germLift_of Y p H hP hT)
end Formalism.L2.FormalSeriesBounds
