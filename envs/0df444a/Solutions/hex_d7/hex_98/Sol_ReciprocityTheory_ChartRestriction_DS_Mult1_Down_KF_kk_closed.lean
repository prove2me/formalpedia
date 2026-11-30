-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF.kk_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:11.10277+00:00
-- url     : https://prove2.me/submissions/d563afb8-b302-462d-96d8-34917942697e

import Definitions.hex_f9.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_BesselIsometryScalar
import Definitions.hex_e2.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_LocalSquareIntegrableKFinite
import Definitions.hex_be.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoWA
import Definitions.hex_45.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JKFinA
import Theorems.hex_77.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_closed_GV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Down ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF
open ReciprocityTheory.ChartRestriction.DS.Mult1 Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : IsClosed {x : Mt k r | (Matrix.of x : Mat k r) ∈ KK k r} := by
  have h1 : IsClosed {x : Mt k r | (Matrix.of x : Mat k r)ᴴ * Matrix.of x = 1} :=
    isClosed_eq ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id) continuous_const
  have e : {x : Mt k r | (Matrix.of x : Mat k r) ∈ KK k r} =
      {y : Mt k r | (Matrix.of y : Mat k r) ∈ GV k r} ∩ {x : Mt k r | (Matrix.of x : Mat k r)ᴴ * Matrix.of x = 1} := by
    ext x
    exact and_congr_right fun _ => Matrix.mem_unitaryGroup_iff'
  rw [e]
  exact (SquareIntegrabilityOnOrbit.closed_GV h).inter h1
end ReciprocityTheory.ChartRestriction.DS.Mult1.Down.KF
