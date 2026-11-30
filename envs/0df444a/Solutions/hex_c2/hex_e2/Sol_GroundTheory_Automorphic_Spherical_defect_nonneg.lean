-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.defect_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:30:26.452767+00:00
-- url     : https://prove2.me/submissions/d75c47bc-9e83-4616-b660-941a1afac641

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_70.hex_e7.Thm_GroundTheory_Automorphic_Spherical_mul_tailSum_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {ν : Fin n → ℤ} (hν : Antitone ν) : 0 ≤ defect ν :=
  Finset.sum_nonneg fun m _ => by
    have := mul_tailSum_le hν (Nat.lt_succ_iff.1 m.2)
    linarith
end GroundTheory.Automorphic.Spherical
