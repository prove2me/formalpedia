-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.cobd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:21:10.97232+00:00
-- url     : https://prove2.me/submissions/a9a98de6-d840-4fa3-8765-92ff9e6c13c1

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_cc.hex_10.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_hadd
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution (X : PS C 1 dd) :
    cobd G.F X = ev (n := 2) ![G.F] X - ev (n := 2) ![pt C dd 0] X - ev (n := 2) ![pt C dd 1] X := by
  unfold cobd
  rw [hadd G]
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
