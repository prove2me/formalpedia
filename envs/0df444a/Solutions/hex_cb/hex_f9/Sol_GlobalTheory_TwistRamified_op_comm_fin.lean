-- Prove2me | solution 1 for GlobalTheory.TwistRamified.op_comm_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:20.196159+00:00
-- url     : https://prove2.me/submissions/7a48e4c0-1423-49bf-9d08-10cb08659006

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_ff.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationDivZpowOrd
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalTwistRamifiedCharNeSelf
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CuspRep_lie_rt_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.TwistRamified
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.TwistRamified
theorem _root_.solution (π : CuspSub E a) (o : Op E a) (ho : ∀ k, o ≠ .fin k) (g : GL (Fin a) (Af E)) (y : π.V) :
    π.op o (π.finPart g y) = π.finPart g (π.op o y) := by
  refine Subtype.ext ?_
  cases o with
  | fin k => exact (ho k rfl).elim
  | cpt u =>
    change (rt E a (infGL E a (Unitary.toUnits u)) * rt E a (finGL E a g)) y.1 =
      (rt E a (finGL E a g) * rt E a (infGL E a (Unitary.toUnits u))) y.1
    rw [← map_mul, ← map_mul, infGL_comm]
  | lie X => exact LinearMap.congr_fun (lie_rt_fin X g) y.1
end GlobalTheory.TwistRamified
