-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.ProdSupp.suppAt_subset_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:02:17.037131+00:00
-- url     : https://prove2.me/submissions/dd1da541-c090-4f52-a26d-2eda01e223d4

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Theorems.hex_73.hex_51.Thm_GlobalTheory_CompanionTheory_PlaneSA_ProdSupp_suppAt_empty_eq_one
import Theorems.hex_73.hex_db.Thm_GlobalTheory_CompanionTheory_PlaneSA_ProdSupp_exists_mul_of_mem_insert
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
variable {F : Type} [Field F] [NumberField F] {d β : F}
namespace GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
theorem _root_.solution :
    ∀ {F : Type} [Field F] [NumberField F] (d β : F) (N : Set (Q d β (AF F))), (1 : Q d β (AF F)) ∈ N →
      (∀ x ∈ N, ∀ y ∈ N, x * y ∈ N) → (∀ u : Pl F, SuppAt d β {u} ⊆ N) →
      ∀ T : Finset (Pl F), SuppAt d β (T : Set (Pl F)) ⊆ N := by
  intro F _ _ d β N h1 hmul hu T
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro g hg
    rw [Finset.coe_empty] at hg
    rw [suppAt_empty_eq_one hg]
    exact h1
  | insert u T _ ih =>
    intro g hg
    rw [Finset.coe_insert] at hg
    obtain ⟨g', hg', h, hh, rfl⟩ := exists_mul_of_mem_insert hg
    exact hmul _ (ih hg') _ (hu u hh)
end GlobalTheory.CompanionTheory.PlaneSA.ProdSupp
