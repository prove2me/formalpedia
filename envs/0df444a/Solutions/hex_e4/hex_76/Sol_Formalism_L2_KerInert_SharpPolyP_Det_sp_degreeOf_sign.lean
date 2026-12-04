-- Prove2me | solution 1 for Formalism.L2.KerInert.SharpPolyP.Det.sp_degreeOf_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:24:51.850161+00:00
-- url     : https://prove2.me/submissions/ff972099-738d-43cb-941e-283de7d30420

import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_a6.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SharpPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.SharpPolyP Formalism.L2.KerInert.SharpPolyP.Det
variable {K : Type*} [Field K] {σ : Type*}
namespace Formalism.L2.KerInert.SharpPolyP.Det
theorem _root_.solution {m : Type*} [Fintype m] [DecidableEq m] (π : Equiv.Perm m) (v : σ) :
    degreeOf v (((Equiv.Perm.sign π : ℤ) : MvPolynomial σ K)) = 0 := by
  rw [← map_intCast (MvPolynomial.C (σ := σ) (R := K)), degreeOf_C]
end Formalism.L2.KerInert.SharpPolyP.Det
