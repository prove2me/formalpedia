-- Prove2me | solution 1 for Formalism.L2.KerInert.oneCopyLoc_of_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:31.975908+00:00
-- url     : https://prove2.me/submissions/d6f45589-be65-4a5d-a821-4c9250e4c3c8

import Definitions.hex_8f.hex_86.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_NotSquareOfJacobiNegOne
import Definitions.hex_ad.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMScale
import Definitions.hex_0a.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMModelS
import Definitions.hex_9c.hex_8d.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMReadS
import Definitions.hex_b0.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMCoord
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_37.hex_ce.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_OneCopyTh1SOfIsom
import Theorems.hex_47.hex_80.Thm_Formalism_L2_KerInert_oneCopyTh1S_of_isom
import Theorems.hex_be.hex_1f.Thm_Formalism_L2_KerInert_MModelS_model_series_algebraic
import Theorems.hex_c7.hex_ba.Thm_Formalism_L2_KerInert_change_of_parameters_const_scale
import Theorems.hex_2e.hex_2f.Thm_Formalism_L2_KerInert_coordTie_of_algZero
import Theorems.hex_f7.hex_d8.Thm_Formalism_L2_KerInert_lattice_extension
import Theorems.hex_72.hex_47.Thm_Formalism_L2_KerInert_oneCopyLoc_ofS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
variable [Fact _root_.Formalism.L2.Th1.CM.CM2]
namespace Formalism.L2.KerInert
theorem _root_.solution (hI : IsomONB) (hz : AlgZero) : OneCopyLoc :=
  oneCopyLoc_ofS lattice_extension (oneCopyTh1S_of_isom hI) (coordTie_of_algZero hz) MModelS.model_series_algebraic change_of_parameters_const_scale
end Formalism.L2.KerInert
