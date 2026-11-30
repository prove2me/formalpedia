-- Prove2me | solution 1 for GlobalTheory.Growth.mem_selOn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:56:51.788383+00:00
-- url     : https://prove2.me/submissions/b4f3aef7-8618-4fca-999c-b5bc022ab10d

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
import Theorems.hex_26.hex_4e.Thm_GlobalTheory_Growth_mem_unrAt_iff
import Theorems.hex_0a.hex_7c.Thm_GlobalTheory_Growth_mem_bkCond_of
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {bkP : BKPh X}
  {i : X.Tw}
variable {r : ℕ} {ρ : GE N →* GL (Fin r) (X.O0 i)} {R : Type} [CommRing R] [Algebra (X.O0 i) R] {κ : GE N →* Rˣ}
  {Q Q' : Finset (PlE D.host)} {V : Fin 2 → PlE D.host}
namespace GlobalTheory.Growth
theorem _root_.solution {B : Type} [AddCommGroup B] [Module R B] [TopologicalSpace B] [DiscreteTopology B]
    (hQ : ∀ v, v ∈ Q' ↔ v ∈ Q ∨ ∃ j, v = V j)
    (hV : ∀ j, ((X.l i : ℕ) : 𝓞 D.host.E) ∉ (V j).asIdeal ∧ V j ∉ Spl i ∧ V j ∉ Q)
    (hI : ∀ j, ∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 (V j)), ∀ m, repOn ρ κ B σ m = m) (z : Z1 (repOn ρ κ B)) :
    Submodule.Quotient.mk z ∈ selOn bkP i ρ κ B Q ↔ Submodule.Quotient.mk z ∈ selOn bkP i ρ κ B Q' ∧
      ∀ j, ∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 (V j)), z.1 σ = 0 := by
  refine (mem_Sel _ _ _ _ _).trans (Iff.trans ?_ (and_congr_left' (mem_Sel _ _ _ _ _).symm))
  refine ⟨fun h => ⟨fun v => ?_, fun j => ?_⟩, fun ⟨h, h'⟩ v => ?_⟩
  · exact mem_bkCond_of (h v) fun _ h2 => Or.inl fun h3 => h2 (Or.imp id (fun h => (hQ v).2 (Or.inl h)) h3)
  · have hv := h (V j)
    unfold Formalism.GaloisCohomology.bkCond at hv
    rw [if_neg (hV j).1, if_neg fun h => h.elim (hV j).2.1 (hV j).2.2] at hv
    exact (mem_unrAt_iff (hI j) z).1 hv
  · refine mem_bkCond_of (h v) fun _ h3 => ?_
    by_cases h2 : v ∈ Spl i ∪ (Q' : Set (PlE D.host))
    · rcases h2 with h2 | h2
      · exact absurd (Or.inl h2) h3
      · rcases (hQ v).1 h2 with h4 | ⟨j, rfl⟩
        · exact absurd (Or.inr h4) h3
        · exact Or.inr ((mem_unrAt_iff (hI j) z).2 (h' j))
    · exact Or.inl h2
end GlobalTheory.Growth
