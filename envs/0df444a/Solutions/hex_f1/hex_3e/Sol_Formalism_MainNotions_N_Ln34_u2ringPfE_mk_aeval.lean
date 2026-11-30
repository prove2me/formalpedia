-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.u2ringPfE_mk_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:35:24.252916+00:00
-- url     : https://prove2.me/submissions/c57deb11-ca4d-42d7-864d-008836262302

import Mathlib
import Definitions.hex_10.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfDMain
import Definitions.hex_58.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U2ringPfEMkAeval
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
local notation "mkI" y => Ideal.Quotient.mk (DualFramesAlt.eigenRingInvariants.Ia y)
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {x y : O} {P : PowerSeries O} (hP : (mkI x) P = (mkI x) (PowerSeries.C y))
    (E : Polynomial O) :
    (mkI x) (Polynomial.aeval P E) = (mkI x) (PowerSeries.C (E.eval y)) := by
  have h1 : (mkI x) (Polynomial.aeval P E) =
      Polynomial.aeval ((mkI x) P) E := by
    rw [← Ideal.Quotient.mkₐ_eq_mk O, Polynomial.aeval_algHom_apply]
  rw [h1, hP, ← Ideal.Quotient.mkₐ_eq_mk O, Polynomial.aeval_algHom_apply]
  congr 1
  show Polynomial.aeval (PowerSeries.C y) E = PowerSeries.C (E.eval y)
  rw [show (PowerSeries.C y : PowerSeries O) = algebraMap O (PowerSeries O) y by
    rw [PowerSeries.algebraMap_apply]; rfl, Polynomial.aeval_algebraMap_apply]
  rw [PowerSeries.algebraMap_apply]; rfl
end Formalism.MainNotions.N.Ln34
