-- Prove2me | solution 3 for GlobalTheory.FunctorialityH2.phi_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:33:43.536482+00:00
-- url     : https://prove2.me/submissions/72e8ab6b-a572-488e-8f33-1e1e5a830adb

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
theorem solution (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [ContinuousSMul O M] (m : M) :
    phi ε z M m = mapH2 (twist ε O) (twist ε M) (LinearMap.toSpanSingleton O M m)
      (cont_span M m) (span_twist ε M m) z := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold phi; try unfold mapH2; try unfold twist; first | rfl | simp_all | ring | omega | grind | aesop)
