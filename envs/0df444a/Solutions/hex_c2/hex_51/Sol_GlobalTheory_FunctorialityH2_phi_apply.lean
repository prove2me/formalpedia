-- Prove2me | solution 1 for GlobalTheory.FunctorialityH2.phi_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:52.427677+00:00
-- url     : https://prove2.me/submissions/d0ce854f-635c-49fe-a405-65773dcf0c76

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open GlobalTheory GlobalTheory.FunctorialityH2
variable {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O]
  {G : Type} [Group G] [TopologicalSpace G] (ε : G →* Oˣ)
variable (z : H2 (twist ε O))
namespace GlobalTheory.FunctorialityH2
theorem _root_.solution (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [ContinuousSMul O M] (m : M) :
    phi ε z M m = mapH2 (twist ε O) (twist ε M) (LinearMap.toSpanSingleton O M m)
      (cont_span M m) (span_twist ε M m) z := rfl
end GlobalTheory.FunctorialityH2
