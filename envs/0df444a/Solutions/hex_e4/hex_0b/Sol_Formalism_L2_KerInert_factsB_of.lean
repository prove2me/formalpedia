-- Prove2me | solution 1 for Formalism.L2.KerInert.factsB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:13:32.905238+00:00
-- url     : https://prove2.me/submissions/37d88322-67ba-4e24-9b26-0490a84ec403

import Definitions.hex_fe.hex_b3.Def_Formalism_LocalToGlobal_InertKernelTheory_AdmissibleEleventhInert
import Definitions.hex_b6.hex_c4.Def_Formalism_LocalToGlobal_InertKernelTheory_FinalB
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_37.hex_ce.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_OneCopyTh1SOfIsom
import Definitions.hex_7e.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApproxTheta
import Theorems.hex_62.hex_ab.Thm_Formalism_L2_KerInert_unit_substitution_local
import Theorems.hex_f1.hex_d2.Thm_Formalism_L2_KerInert_AlgGrP_algZero_of_transPrime
import Theorems.hex_93.hex_f8.Thm_Formalism_L2_KerInert_MMOnb_globONB_of
import Theorems.hex_fe.hex_e7.Thm_Formalism_L2_KerInert_oneCopyLoc_of_isom
import Theorems.hex_9f.hex_bb.Thm_Formalism_L2_KerInert_unitSubst_of_loc
import Theorems.hex_51.hex_c1.Thm_Formalism_L2_KerInert_weakApprox_of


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
theorem _root_.solution (h : WeakApproxOrthonormalBasesThetaAlgebraicity) : FactsB :=
  ⟨weakApprox_of h.1, unitSubst_of_loc unit_substitution_local, unit_substitution_local, MMOnb.globONB_of h.2.1,
    oneCopyLoc_of_isom h.2.2.1 (AlgGrP.algZero_of_transPrime h.2.2.2), h.2.2.2⟩
end Formalism.L2.KerInert
