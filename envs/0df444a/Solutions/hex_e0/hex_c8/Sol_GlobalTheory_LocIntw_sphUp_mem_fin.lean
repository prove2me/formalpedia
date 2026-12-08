-- Prove2me | solution 1 for GlobalTheory.LocIntw.sphUp_mem_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:40:43.631921+00:00
-- url     : https://prove2.me/submissions/b065903e-d33d-4c84-a4bb-2a05a4ee9ac0

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_6d.hex_34.Thm_GlobalTheory_LocIntw_sphUp_mem
import Theorems.hex_89.hex_81.Thm_GlobalTheory_LocIntw_isCompact_KUpFin
import Theorems.hex_81.hex_ac.Thm_GlobalTheory_LocIntw_isIwasawaUp_fin
import Theorems.hex_1e.hex_ae.Thm_GlobalTheory_Doubling_continuous_absEv
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocIntw
open Formalism.BasicNotions Formalism.L2.Theta Formalism.IndefR.Datum
variable (D : D7) (n : ℕ)
namespace GlobalTheory.LocIntw
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) (s : ℂ) :
    sphUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEv D.host.F D.host.E v) (KUpFin _ _ v) s ∈
      psUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEv D.host.F D.host.E v) (KUpFin _ _ v) 1 s :=
  sphUp_mem (isIwasawaUp_fin D n v) (continuous_absEv v) (isCompact_KUpFin v) s
end GlobalTheory.LocIntw
