-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.ioFockAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:44.724077+00:00
-- url     : https://prove2.me/submissions/9553a115-602e-46d7-a1c9-df709a603523

import Definitions.hex_19.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_TopOddNeEnd
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Theorems.hex_e6.hex_86.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioExp_inj
import Theorems.hex_b9.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_ioBlock_monomial
import Theorems.hex_e9.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_fock_monoMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution : IoFockAt := by
  intro C0 CE1 CE2 X K _ hp j b u u'
  let f : MvPolynomial (BV C0 CE1 CE2 X j) K →ₗ[K] MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) K :=
    (LinearMap.mulLeft K (digitMon K C0 CE1 CE2 X j b * sTopMon K X.p C0 CE1 CE2 X j b)).comp
      (aeval (fun v => (MvPolynomial.X (symVar C0 CE1 CE2 X j v) :
        MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) K) ^ symLev X.p C0 CE1 CE2 X j v)).toLinearMap
  exact fock_monoMap f (ioExp C0 CE1 CE2 X j b) (ioExp_inj C0 CE1 CE2 X hp j b)
    (fun μ c => ioBlock_monomial C0 CE1 CE2 X K j b μ c) u u'
end Formalism.MainNotions.ColumnSystems.Pf
