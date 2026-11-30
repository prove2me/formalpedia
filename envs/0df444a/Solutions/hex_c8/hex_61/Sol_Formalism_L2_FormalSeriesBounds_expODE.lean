-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.expODE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:46:14.252223+00:00
-- url     : https://prove2.me/submissions/11e8c622-2373-412a-bb45-12e148f63de6

import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_CharacterGerms_PullbackLogCoordsEvalZero
import Definitions.hex_15.hex_95.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCartFB
import Definitions.hex_ac.hex_2f.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfUnitGerm
import Theorems.hex_a4.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_VP_eqA
import Theorems.hex_8c.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_VP_eqK
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
    (Y : FBChart C V O dd) : ExpODESt Y := by
  intro i j
  have hFK : Y.B.FK C = Y.B.G.F := by
    funext q
    show MvPowerSeries.map (algebraMap C C) (Y.B.G.F q) = _
    simp
  rw [hFK]

  let A : Matrix (Fin dd) (Fin dd) (MvPowerSeries (Fin dd) C) := fun a k =>
    MvPowerSeries.subst (exZero Y) (MvPowerSeries.pderiv C ((1 : Fin 2), a) (Y.B.G.F k))
  let Jt : Matrix (Fin dd) (Fin dd) (MvPowerSeries (Fin dd) C) := fun k m => VP.J Y m k
  let D : Matrix (Fin dd) (Fin dd) (MvPowerSeries (Fin dd) C) := fun m n =>
    MvPowerSeries.pderiv C m (VP.e Y n)
  have hAJ : A * Jt = 1 := by
    refine Matrix.ext fun a m => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (VP.eqA Y m a).trans ?_
    by_cases h : m = a
    · subst h; simp
    · simp [h, Ne.symm h]
  have hJD : Jt * D = 1 := by
    refine Matrix.ext fun k n => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine (VP.eqK Y n k).trans ?_
    by_cases h : n = k
    · subst h; simp
    · simp [h, Ne.symm h]
  have hDA : D = A := calc
    D = (A * Jt) * D := by rw [hAJ, Matrix.one_mul]
    _ = A * (Jt * D) := Matrix.mul_assoc A Jt D
    _ = A := by rw [hJD, Matrix.mul_one]
  exact congrFun (congrFun hDA i) j
end Formalism.L2.FormalSeriesBounds
