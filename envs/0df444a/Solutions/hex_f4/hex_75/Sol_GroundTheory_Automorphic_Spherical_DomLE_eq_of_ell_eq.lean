-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.DomLE.eq_of_ell_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:18.078881+00:00
-- url     : https://prove2.me/submissions/9cdb57d2-dac7-452f-8ddb-820b112ffd2f

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_eb.hex_2f.Thm_GroundTheory_Automorphic_Spherical_eq_of_tailSum_eq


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
namespace DomLE
theorem _root_.solution {l ν : Fin n → ℤ} (h : DomLE l ν) (he : ell l = ell ν) : l = ν := by
  have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun m _ => h.1 _ (Nat.lt_succ_iff.1 m.2))).1 he.symm
  refine eq_of_tailSum_eq fun m hm => ?_
  exact (hall ⟨m, Nat.lt_succ_iff.2 hm⟩ (Finset.mem_univ _)).symm
end DomLE
end GroundTheory.Automorphic.Spherical
