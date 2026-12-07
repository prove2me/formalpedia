-- Prove2me | solution 2 for LateralTheory.KummerTheory.ConeAlgPf.sres_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:37:26.572537+00:00
-- url     : https://prove2.me/submissions/368281aa-d23f-4776-bbf4-d0b5ec17603e

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]
theorem solution {F : Shv Λ} {V U : Scheme.{0}} (g : V ⟶ U) {ι : Type*} (t : Finset ι) (f : ι → Sec F U) :
    Sec.res g (∑ i ∈ t, f i) = ∑ i ∈ t, Sec.res g (f i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
