-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePLSmall.lg_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:38:23.918127+00:00
-- url     : https://prove2.me/submissions/a1946fa9-5f3a-4a36-ba90-063455d80b00

import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
import Definitions.hex_fd.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePLSmall
open PartialDerivEval RowTiePE0 RowTiePProj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.RowTiePLSmall
theorem _root_.solution (Y : FBChart C V O dd) (i : Fin dd) : constantCoeff (Y.lg i) = 0 := by
  have h := Y.lg_lin i 0 (by simp)
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h]
  simp [MvPowerSeries.coeff_X]
  exact (Finsupp.single_ne_zero.2 one_ne_zero).symm
end Formalism.L2.FormalSeriesBounds.RowTiePLSmall
