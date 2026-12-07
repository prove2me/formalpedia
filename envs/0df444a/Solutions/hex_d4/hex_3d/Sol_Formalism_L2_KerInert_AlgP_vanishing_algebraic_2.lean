-- Prove2me | solution 2 for Formalism.L2.KerInert.AlgP.vanishing_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:53:38.040631+00:00
-- url     : https://prove2.me/submissions/5f5c192d-53a2-470f-a6e6-39df8c6d69b9

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
import Theorems.hex_4f.hex_92.Thm_Formalism_L2_KerInert_AlgP_kernel_torsion_translates_algebraic
import Theorems.hex_a3.hex_9d.Thm_Formalism_L2_KerInert_AlgP_zeroAlg_of_kerTrans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.ZeroAlg := zeroAlg_of_kerTrans kernel_torsion_translates_algebraic
end Formalism.L2.KerInert.AlgP
