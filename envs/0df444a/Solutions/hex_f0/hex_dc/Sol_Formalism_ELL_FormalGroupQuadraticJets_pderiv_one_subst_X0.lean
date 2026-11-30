-- Prove2me | solution 1 for Formalism.ELL.FormalGroupQuadraticJets.pderiv_one_subst_X0
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T22:19:54.10007+00:00
-- url     : https://prove2.me/submissions/b624496f-aa6d-4ce2-a50c-7957cf562b4f

import Definitions.hex_a9.hex_10.Def_Formalism_EllipticTorsion_JetsCube
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_e6.hex_64.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsTwo
import Theorems.hex_ce.hex_f8.Thm_Formalism_G_LogCR_pderiv_psubst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupQuadraticJets
open Formalism.G.LogCR
variable {K : Type*} [CommRing K]
namespace Formalism.ELL.FormalGroupQuadraticJets
theorem _root_.solution (g : PowerSeries K) :
    MvPowerSeries.pderiv K 1 (g.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K))
      = 0 := by
  rw [pderiv_psubst (MvPowerSeries.constantCoeff_X _)]
  simp [MvPowerSeries.pderiv_X]
end Formalism.ELL.FormalGroupQuadraticJets
