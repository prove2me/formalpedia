-- Prove2me | solution 1 for GlobalTheory.LocIntw.sphUp_mem_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:40:41.146484+00:00
-- url     : https://prove2.me/submissions/da10cd48-478f-46d0-a610-a8c2499d0fc4

import Mathlib
import Definitions.hex_e3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedHermN
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBlockMatrixTwoByTwoFinEq
import Theorems.hex_6d.hex_34.Thm_GlobalTheory_LocIntw_sphUp_mem
import Theorems.hex_93.hex_49.Thm_GlobalTheory_LocIntw_isCompact_KUpArch
import Theorems.hex_97.hex_80.Thm_GlobalTheory_LocIntw_isIwasawaUp_arch
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_e7.hex_42.Thm_GlobalTheory_Doubling_continuous_absEw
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
theorem _root_.solution (w : InfinitePlace D.host.F) (s : ℂ) :
    sphUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEw D.host.F D.host.E w) (KUpArch _ _ w) s ∈
      psUp _ D.sp.cm.sig (StdUnn.Jst D n) (absEw D.host.F D.host.E w) (KUpArch _ _ w) 1 s :=
  sphUp_mem (isIwasawaUp_arch D n w) (continuous_absEw w) (isCompact_KUpArch (isCMExt_host D) w) s
end GlobalTheory.LocIntw
