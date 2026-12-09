-- Prove2me | solution 1 for Formalism.L2.KerInert.isomONB_ofLB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:58.774195+00:00
-- url     : https://prove2.me/submissions/c2597b8d-e86e-4612-a523-e8190b8f8f04

import Definitions.hex_a0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfWeakApprox
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Definitions.hex_bd.hex_0f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMIsom
import Definitions.hex_ff.hex_b8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMConj
import Definitions.hex_49.hex_ec.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BlockFourfoldHOneEqHOne
import Definitions.hex_75.hex_f7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConjugationFixedClosure
import Definitions.hex_50.hex_1f.Def_Formalism_LocalToGlobal_InertKernelTheory_IntegralInertOfApproxBasis
import Theorems.hex_13.hex_82.Thm_Formalism_L2_KerInert_conjugation_extension_inert
import Theorems.hex_05.hex_19.Thm_Formalism_L2_KerInert_conjugation_fixed_closure
import Theorems.hex_10.hex_06.Thm_Formalism_L2_KerInert_isomONB_of_facts
import Theorems.hex_a0.hex_6d.Thm_Formalism_L2_KerInert_rational_coordinates


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.KerInert
namespace Formalism.L2.KerInert
theorem _root_.solution (hLB : LocBasisMM) : IsomONB :=
  isomONB_of_facts conjugation_extension_inert hLB rational_coordinates conjugation_fixed_closure
end Formalism.L2.KerInert
