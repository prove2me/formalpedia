-- Prove2me | solution 1 for P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__etale_surj_234a2729c6d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:54:21.155379+00:00
-- url     : https://prove2.me/submissions/295ca15e-bc9e-4bd1-846b-f74a324f46c7

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Theorems.hex_9f.hex_91.Thm_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_kf_etale
import Theorems.hex_6b.hex_a0.Thm_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_kf_comap_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]
variable (q : ℕ) [NeZero q] (V : Scheme.{0}) (b : (Γ(V, ⊤))ˣ)
namespace LateralTheory.E.H2CurveOrder.LeafUnitRootPf
theorem _root_.solution (hq : IsUnit (q : Γ(V, ⊤))) : Etale (kπ q V b) ∧ Surjective (kπ q V b) := by
  have := kf_etale q hq b
  have h1 : Etale (Spec.map (kφ q V b)) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 this
  have h2 : Surjective (Spec.map (kφ q V b)) := by
    refine ((flat_and_surjective_SpecMap_iff (kφ q V b)).2 ?_).2
    refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2 ⟨?_, kf_comap_surj q b⟩
    exact RingHom.flat_algebraMap_iff.2 inferInstance
  exact ⟨inferInstance, inferInstance⟩
end LateralTheory.E.H2CurveOrder.LeafUnitRootPf
